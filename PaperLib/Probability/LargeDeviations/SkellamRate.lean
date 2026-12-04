module

public import PaperLib.Probability.LargeDeviations.CramerRate
public import PaperLib.Probability.LargeDeviations.InverseContraction
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import TauCeti.Probability.Distributions.Skellam.Basic
public import TauCeti.Probability.LargeDeviations.Contraction
public import TauCeti.Probability.Renewal.Exponential.Basic

import PaperLib.Probability.LargeDeviations.Cramer
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Skellam.Transforms

/-!
# Poisson and Skellam Large-Deviation Rate Functions

Large-deviation theory of the Poisson relative-entropy rate function `poissonRate` ($\Psi$) and the
Skellam bidirectional Poisson difference rate function `skellamRate` ($\Gamma$): Fenchel–Legendre
duality, joint lower semicontinuity and convexity, `1`-homogeneity, countable log-sum
subadditivity, infimal-convolution attainment, logarithmic and `Real.arsinh` closed forms, parallel
rate additivity, and discrete- and continuous-speed `HasLDP` theorems.

## Main declarations

- `ProbabilityTheory.poissonRate`, `ProbabilityTheory.poissonRate_eq_iSup`,
  `ProbabilityTheory.ofReal_le_two_mul_poissonRate_add`,
  `ProbabilityTheory.lowerSemicontinuous_poissonRate`, `ProbabilityTheory.poissonRate_combo_le`,
  `ProbabilityTheory.poissonRate_tsum_le`, `ProbabilityTheory.cramerRate_natCast_poissonMeasure`,
  `ProbabilityTheory.isGoodRateFunction_poissonRate`.
- `ProbabilityTheory.skellamRate`, `ProbabilityTheory.skellamRate_eq_poissonRate_opt`,
  `ProbabilityTheory.skellamRate_eq_iSup`, `ProbabilityTheory.skellamRate_of_pos_log`,
  `ProbabilityTheory.skellamRate_of_pos_arsinh`, `ProbabilityTheory.skellamRate_zero_arg`,
  `ProbabilityTheory.skellamRate_mul`, `ProbabilityTheory.skellamRate_eq_zero_iff`.
- `ProbabilityTheory.cramerRate_intCast_skellamMeasure`,
  `ProbabilityTheory.lowerSemicontinuous_skellamRate`, `ProbabilityTheory.skellamRate_combo_le`,
  `ProbabilityTheory.isGoodRateFunction_skellamRate`, `ProbabilityTheory.skellamRate_infConv_eq`,
  `ProbabilityTheory.contractedRate_sub_poissonRate`,
  `ProbabilityTheory.contractedRate_add_skellamRate`.
- `ProbabilityTheory.hasLDP_skellam_empiricalMean`, `ProbabilityTheory.hasLDP_skellamMeasure_nat`,
  `ProbabilityTheory.hasLDP_skellamMeasure_invSpeedReal`,
  `ProbabilityTheory.hasLDP_poissonMeasure_invSpeedReal`,
  `ProbabilityTheory.hasLDP_renewalCountNat_invSpeedReal`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. The Poisson relative-entropy rate function -/

/-- The **Poisson relative-entropy rate function** $\Psi(a, b) \in [0, \infty]$. -/
def poissonRate (a b : ℝ) : ℝ≥0∞ :=
  if 0 < a ∧ 0 < b then ENNReal.ofReal (a * Real.log (a / b) + b - a)
  else if a = 0 ∧ 0 ≤ b then ENNReal.ofReal b else ∞

/-- Definitional piecewise expansion of `poissonRate`. -/
theorem poissonRate_def (a b : ℝ) :
    poissonRate a b = if 0 < a ∧ 0 < b then ENNReal.ofReal (a * Real.log (a / b) + b - a)
      else if a = 0 ∧ 0 ≤ b then ENNReal.ofReal b else ∞ := by rfl

private lemma poissonRate_real_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ a * Real.log (a / b) + b - a := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hlog
  have hba : a * (b / a - 1) = b - a := by field_simp [ha.ne']
  rw [Real.log_div ha.ne' hb.ne']; linarith [mul_le_mul_of_nonneg_left hlog ha.le]

/-- Boundary evaluation `poissonRate 0 b = ENNReal.ofReal b` for `0 ≤ b`. -/
@[simp] theorem poissonRate_zero_left {b : ℝ} (hb : 0 ≤ b) :
    poissonRate 0 b = ENNReal.ofReal b := by simp [poissonRate, hb]

/-- Diagonal vanishing `poissonRate a a = 0` for `0 ≤ a`. -/
@[simp] theorem poissonRate_self {a : ℝ} (ha : 0 ≤ a) : poissonRate a a = 0 := by
  rcases eq_or_lt_of_le ha with rfl | hpos <;> simp [poissonRate, *]

/-- Evaluation of `poissonRate a b` for `0 < a` and `0 < b`. -/
theorem poissonRate_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    poissonRate a b = ENNReal.ofReal (a * Real.log (a / b) + b - a) := by simp [poissonRate, ha, hb]

/-- `poissonRate a b = ∞` whenever `a < 0`. -/
theorem poissonRate_eq_top_of_lt_zero_left {a : ℝ} (ha : a < 0) (b : ℝ) : poissonRate a b = ∞ := by
  simp [poissonRate, not_lt_of_gt ha, ha.ne]

/-- `poissonRate a b = ∞` whenever `b < 0`. -/
theorem poissonRate_eq_top_of_lt_zero_right (a : ℝ) {b : ℝ} (hb : b < 0) :
    poissonRate a b = ∞ := by simp [poissonRate, not_lt_of_gt hb, not_le_of_gt hb]

/-- `poissonRate a 0 = ∞` whenever `0 < a`. -/
theorem poissonRate_pos_zero {a : ℝ} (ha : 0 < a) : poissonRate a 0 = ∞ := by
  simp [poissonRate, ha.ne']

/-- For `0 ≤ b`, `poissonRate a b = 0` if and only if `a = b`. -/
theorem poissonRate_eq_zero_iff {a b : ℝ} (hb : 0 ≤ b) : poissonRate a b = 0 ↔ a = b := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact poissonRate_self hb⟩
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [poissonRate_eq_top_of_lt_zero_left ha] at h; exact absurd h ENNReal.top_ne_zero
  · rw [poissonRate_zero_left hb, ENNReal.ofReal_eq_zero] at h; linarith
  · rcases eq_or_lt_of_le hb with rfl | hbpos
    · rw [poissonRate_pos_zero ha] at h; exact absurd h ENNReal.top_ne_zero
    · rw [poissonRate_of_pos ha hbpos, ENNReal.ofReal_eq_zero] at h
      by_contra hab
      have hne : b / a ≠ 1 := fun heq ↦ hab (div_eq_one_iff_eq ha.ne' |>.mp heq).symm
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hbpos ha) hne
      rw [Real.log_div hbpos.ne' ha.ne'] at hlt
      rw [Real.log_div ha.ne' hbpos.ne'] at h
      have hba : a * (b / a - 1) = b - a := by field_simp [ha.ne']
      linarith [mul_lt_mul_of_pos_left hlt ha]

/-- Effective-domain characterization `poissonRate a b ≠ ∞ ↔ 0 ≤ a ∧ 0 ≤ b ∧ (b = 0 → a = 0)`. -/
theorem poissonRate_ne_top_iff {a b : ℝ} :
    poissonRate a b ≠ ∞ ↔ 0 ≤ a ∧ 0 ≤ b ∧ (b = 0 → a = 0) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp [poissonRate_eq_top_of_lt_zero_left ha, not_le_of_gt ha]
  · rcases lt_or_ge b 0 with hb | hb
    · simp [poissonRate_eq_top_of_lt_zero_right 0 hb, not_le_of_gt hb]
    · simp [poissonRate_zero_left hb, hb]
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · simp [poissonRate_eq_top_of_lt_zero_right a hb, not_le_of_gt hb]
    · simp [poissonRate_pos_zero ha, ha.ne']
    · simp [poissonRate_of_pos ha hb, ha.le, hb.le, hb.ne']

/-- Nonnegative `1`-homogeneity of `poissonRate`. -/
theorem poissonRate_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    poissonRate (c * a) (c * b) = ENNReal.ofReal c * poissonRate a b := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp
  · by_cases hpos : 0 < a ∧ 0 < b
    · rw [poissonRate_of_pos (mul_pos hcpos hpos.1) (mul_pos hcpos hpos.2),
        poissonRate_of_pos hpos.1 hpos.2, mul_div_mul_left _ _ hcpos.ne',
        ← ENNReal.ofReal_mul hcpos.le]; congr 1; ring
    · by_cases hz : a = 0 ∧ 0 ≤ b
      · rcases hz with ⟨rfl, hb⟩
        rw [mul_zero, poissonRate_zero_left (mul_nonneg hcpos.le hb), poissonRate_zero_left hb,
          ENNReal.ofReal_mul hcpos.le]
      · have hca : ¬ (0 < c * a ∧ 0 < c * b) := fun ⟨h1, h2⟩ ↦
          hpos ⟨pos_of_mul_pos_right h1 hcpos.le, pos_of_mul_pos_right h2 hcpos.le⟩
        have hcz : ¬ (c * a = 0 ∧ 0 ≤ c * b) := fun ⟨h1, h2⟩ ↦
          hz ⟨(mul_eq_zero.mp h1).resolve_left hcpos.ne', nonneg_of_mul_nonneg_right h2 hcpos⟩
        simp only [poissonRate, hpos, hz, hca, hcz, ↓reduceIte]
        rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcpos).ne']

/-- Positive `1`-homogeneity of `poissonRate`. -/
theorem poissonRate_mul_left {c a b : ℝ} (hc : 0 < c) :
    poissonRate (c * a) (c * b) = ENNReal.ofReal c * poissonRate a b :=
  poissonRate_mul_of_nonneg hc.le a b

private lemma poissonRate_mul_exp {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    poissonRate (b * Real.exp t) b =
      ENNReal.ofReal (t * (b * Real.exp t) - b * (Real.exp t - 1)) := by
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · simp
  · rw [poissonRate_of_pos (mul_pos hbpos (Real.exp_pos t)) hbpos,
      mul_div_cancel_left₀ _ hbpos.ne', Real.log_exp]; congr 1; ring

/-- **Fenchel–Legendre dual representation of `poissonRate`** for `0 ≤ b` and `a ∈ ℝ`. -/
theorem poissonRate_eq_iSup {b : ℝ} (hb : 0 ≤ b) (a : ℝ) :
    poissonRate a b = ⨆ t : ℝ, ENNReal.ofReal (t * a - b * (Real.exp t - 1)) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [poissonRate_eq_top_of_lt_zero_left ha, eq_comm]; by_contra hne
    set M := (⨆ t : ℝ, ENNReal.ofReal (t * a - b * (Real.exp t - 1))).toReal + 1
    let t := -(M / (-a))
    have ht : t ≤ 0 := neg_nonpos.mpr (div_nonneg (by positivity) (neg_pos.mpr ha).le)
    have hta : t * a = M := by simp [t]; field_simp [ha.ne]
    have hexp : 0 ≤ -b * (Real.exp t - 1) := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hb)
      (sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht))
    have hle : ENNReal.ofReal M ≤ ⨆ s : ℝ, ENNReal.ofReal (s * a - b * (Real.exp s - 1)) :=
      (ENNReal.ofReal_le_ofReal (show M ≤ t * a - b * (Real.exp t - 1) by linarith)).trans
        (le_iSup (fun s : ℝ ↦ ENNReal.ofReal (s * a - b * (Real.exp s - 1))) t)
    linarith [(ENNReal.ofReal_le_iff_le_toReal hne).mp hle]
  · rw [poissonRate_zero_left hb]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
      (iSup_le fun t ↦ ENNReal.ofReal_le_ofReal (by nlinarith [Real.exp_pos t]))
    let t := Real.log ((ε : ℝ) / (b + 1))
    have hbe : b * Real.exp t ≤ (ε : ℝ) := by
      rw [Real.exp_log (by positivity), mul_comm, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith [NNReal.coe_nonneg ε]
    calc ENNReal.ofReal b = ENNReal.ofReal ((t * 0 - b * (Real.exp t - 1)) + b * Real.exp t) := by
          ring_nf
      _ ≤ ENNReal.ofReal (t * 0 - b * (Real.exp t - 1)) + ENNReal.ofReal (b * Real.exp t) :=
          ENNReal.ofReal_add_le
      _ ≤ (⨆ s : ℝ, ENNReal.ofReal (s * 0 - b * (Real.exp s - 1))) + ε :=
          add_le_add (le_iSup (fun s : ℝ ↦ ENNReal.ofReal (s * 0 - b * (Real.exp s - 1))) t)
            (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal hbe)
  · rcases eq_or_lt_of_le hb with rfl | hbpos
    · rw [poissonRate_pos_zero ha, eq_comm]; by_contra hne
      set M := (⨆ t : ℝ, ENNReal.ofReal (t * a - 0 * (Real.exp t - 1))).toReal + 1
      have hta : M / a * a - 0 * (Real.exp (M / a) - 1) = M := by
        rw [zero_mul, sub_zero, div_mul_cancel₀ _ ha.ne']
      have hle : ENNReal.ofReal M ≤ ⨆ s : ℝ, ENNReal.ofReal (s * a - 0 * (Real.exp s - 1)) :=
        hta ▸ le_iSup (fun s : ℝ ↦ ENNReal.ofReal (s * a - 0 * (Real.exp s - 1))) (M / a)
      linarith [(ENNReal.ofReal_le_iff_le_toReal hne).mp hle]
    · rw [poissonRate_of_pos ha hbpos]
      refine le_antisymm ?_ (iSup_le fun t ↦ ENNReal.ofReal_le_ofReal ?_)
      · convert le_iSup (fun t : ℝ ↦ ENNReal.ofReal (t * a - b * (Real.exp t - 1)))
          (Real.log (a / b)) using 2
        rw [Real.exp_log (div_pos ha hbpos)]; field_simp [hbpos.ne']; ring
      · have h1 := Real.add_one_le_exp (t - Real.log (a / b))
        rw [Real.exp_sub, Real.exp_log (div_pos ha hbpos), div_div_eq_mul_div] at h1
        have h3 : a * (Real.exp t * b / a) = b * Real.exp t := by field_simp [ha.ne']
        linarith [mul_le_mul_of_nonneg_left h1 ha.le]

/-- Fenchel–Young inequality for `poissonRate`. -/
theorem ofReal_mul_sub_le_poissonRate {b : ℝ} (hb : 0 ≤ b) (t a : ℝ) :
    ENNReal.ofReal (t * a - b * (Real.exp t - 1)) ≤ poissonRate a b :=
  poissonRate_eq_iSup hb a ▸ le_iSup (fun s : ℝ ↦ ENNReal.ofReal (s * a - b * (Real.exp s - 1))) t

/-- Linear reverse bound `b ≤ 2 * Ψ(a, b) + 2 * a` in `ℝ≥0∞` for `a, b ≥ 0`. -/
theorem ofReal_le_two_mul_poissonRate_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal b ≤ 2 * poissonRate a b + 2 * ENNReal.ofReal a := by
  have hfy := ofReal_mul_sub_le_poissonRate hb (-Real.log 2) a
  have hexp : Real.exp (-Real.log 2) = (2 : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log zero_lt_two]
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have h1 : ENNReal.ofReal (b / 2 - a) ≤ poissonRate a b :=
    (ENNReal.ofReal_le_ofReal (by rw [hexp]; nlinarith)).trans hfy
  calc ENNReal.ofReal b = ENNReal.ofReal (2 * (b / 2 - a) + 2 * a) := by ring_nf
    _ ≤ ENNReal.ofReal (2 * (b / 2 - a)) + ENNReal.ofReal (2 * a) := ENNReal.ofReal_add_le
    _ = 2 * ENNReal.ofReal (b / 2 - a) + 2 * ENNReal.ofReal a := by
        simp [ENNReal.ofReal_mul zero_le_two]
    _ ≤ 2 * poissonRate a b + 2 * ENNReal.ofReal a := by gcongr

/-- Coercivity `poissonRate a b → ∞` as `a → +∞` for fixed `b ≥ 0`. -/
theorem tendsto_poissonRate_atTop {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun a : ℝ ↦ poissonRate a b) atTop (𝓝 ∞) := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro K
  filter_upwards [eventually_gt_atTop ((K : ℝ) + 1 + b * (Real.exp 1 - 1))] with a ha
  have hlt : (K : ℝ≥0∞) < ENNReal.ofReal (1 * a - b * (Real.exp 1 - 1)) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [NNReal.coe_nonneg K])).mpr (by linarith)
  exact hlt.trans_le (ofReal_mul_sub_le_poissonRate hb 1 a)

/-- Joint lower semicontinuity of `(a, b) ↦ poissonRate a b` on `ℝ × ℝ`. -/
theorem lowerSemicontinuous_poissonRate :
    LowerSemicontinuous (fun p : ℝ × ℝ ↦ poissonRate p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ poissonRate p.1 p.2) = fun p ↦
      Set.indicator {q : ℝ × ℝ | q.2 < 0} (fun _ ↦ (∞ : ℝ≥0∞)) p ⊔
        ⨆ t : ℝ, ENNReal.ofReal (t * p.1 - p.2 * (Real.exp t - 1)) := by
    funext ⟨a, b⟩
    rcases lt_or_ge b 0 with hb | hb
    · simp [poissonRate_eq_top_of_lt_zero_right a hb, hb]
    · simp [not_lt_of_ge hb, poissonRate_eq_iSup hb a]
  rw [heq]
  exact ((isOpen_lt continuous_snd continuous_const).lowerSemicontinuous_indicator
    (y := (∞ : ℝ≥0∞)) bot_le).sup (lowerSemicontinuous_iSup fun _ ↦
      (ENNReal.continuous_ofReal.comp ((continuous_const.mul continuous_fst).sub
        (continuous_snd.mul continuous_const))).lowerSemicontinuous)

/-- Lower semicontinuity of `a ↦ poissonRate a b` on `ℝ`. -/
theorem lowerSemicontinuous_poissonRate_left (b : ℝ) :
    LowerSemicontinuous (fun a : ℝ ↦ poissonRate a b) :=
  lowerSemicontinuous_poissonRate.comp (continuous_id.prodMk continuous_const)

/-- Joint convexity of `(a, b) ↦ poissonRate a b` on `ℝ × ℝ`. -/
theorem poissonRate_combo_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (a₁ b₁ a₂ b₂ : ℝ) :
    poissonRate (u * a₁ + v * a₂) (u * b₁ + v * b₂) ≤
      ENNReal.ofReal u * poissonRate a₁ b₁ + ENNReal.ofReal v * poissonRate a₂ b₂ := by
  rcases eq_or_lt_of_le hu with rfl | hupos
  · obtain rfl : v = 1 := by linarith
    simp
  · rcases eq_or_lt_of_le hv with rfl | hvpos
    · obtain rfl : u = 1 := by linarith
      simp
    · rcases lt_or_ge b₁ 0 with hb₁ | hb₁
      · simp [poissonRate_eq_top_of_lt_zero_right a₁ hb₁, ENNReal.mul_top,
          (ENNReal.ofReal_pos.mpr hupos).ne']
      · rcases lt_or_ge b₂ 0 with hb₂ | hb₂
        · simp [poissonRate_eq_top_of_lt_zero_right a₂ hb₂, ENNReal.mul_top,
            (ENNReal.ofReal_pos.mpr hvpos).ne']
        · rw [poissonRate_eq_iSup (add_nonneg (mul_nonneg hu hb₁) (mul_nonneg hv hb₂))]
          refine iSup_le fun t ↦ ?_
          rw [show t * (u * a₁ + v * a₂) - (u * b₁ + v * b₂) * (Real.exp t - 1) =
            u * (t * a₁ - b₁ * (Real.exp t - 1)) + v * (t * a₂ - b₂ * (Real.exp t - 1)) by ring]
          refine ENNReal.ofReal_add_le.trans ?_
          rw [ENNReal.ofReal_mul hu, ENNReal.ofReal_mul hv]
          gcongr <;> exact ofReal_mul_sub_le_poissonRate ‹_› t _

/-- **Countable log-sum subadditivity of `poissonRate`** for nonnegative summable families. -/
theorem poissonRate_tsum_le {ι : Type*} {a b : ι → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) (ha : Summable a) (hb : Summable b) :
    poissonRate (∑' i, a i) (∑' i, b i) ≤ ∑' i, poissonRate (a i) (b i) := by
  rw [poissonRate_eq_iSup (tsum_nonneg hb0)]
  refine iSup_le fun t ↦ ?_
  let x : ι → ℝ := fun i ↦ t * a i - b i * (Real.exp t - 1)
  have hx_sum : Summable x := (ha.mul_left t).sub (hb.mul_right (Real.exp t - 1))
  have hx_pos : Summable (fun i ↦ max (x i) 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _) (fun i ↦ max_le
      ((le_abs_self _).trans ((abs_sub _ _).trans (by
        rw [abs_mul, abs_of_nonneg (ha0 i), abs_mul, abs_of_nonneg (hb0 i), mul_comm (b i)])))
      (add_nonneg (mul_nonneg (abs_nonneg _) (ha0 i)) (mul_nonneg (abs_nonneg _) (hb0 i))))
      ((ha.mul_left |t|).add (hb.mul_left |Real.exp t - 1|))
  rw [← ha.tsum_mul_left t, ← hb.tsum_mul_right (Real.exp t - 1),
    ← Summable.tsum_sub (ha.mul_left t) (hb.mul_right (Real.exp t - 1))]
  calc ENNReal.ofReal (∑' i, x i) ≤ ENNReal.ofReal (∑' i, max (x i) 0) :=
        ENNReal.ofReal_le_ofReal (hx_sum.tsum_le_tsum (fun _ ↦ le_max_left _ _) hx_pos)
    _ = ∑' i, ENNReal.ofReal (max (x i) 0) :=
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ le_max_right _ _) hx_pos
    _ = ∑' i, ENNReal.ofReal (x i) := by simp
    _ ≤ ∑' i, poissonRate (a i) (b i) :=
        tsum_le_tsum fun i ↦ ofReal_mul_sub_le_poissonRate (hb0 i) t (a i)

/-- The univariate Cramér rate function of `poissonMeasure r` is `x ↦ poissonRate x (r : ℝ)`. -/
theorem cramerRate_natCast_poissonMeasure (r : ℝ≥0) (x : ℝ) :
    cramerRate (Nat.cast : ℕ → ℝ) (poissonMeasure r) x = poissonRate x (r : ℝ) := by
  have hm : AEMeasurable (Nat.cast : ℕ → ℝ) (poissonMeasure r) :=
    Measurable.of_discrete.aemeasurable
  rw [← congrFun (cramerRate_id_map hm) x, cramerRate_def,
    show (id : ℝ → ℝ) = fun y ↦ y from rfl, integrableExpSet_id_map_cast_poissonMeasure,
    cgf_id_map_cast_poissonMeasure, image_univ, sSup_range, poissonRate_eq_iSup r.coe_nonneg x]

/-- For every `b ≥ 0`, `x ↦ poissonRate x b` is a good rate function on `ℝ`. -/
theorem isGoodRateFunction_poissonRate {b : ℝ} (hb : 0 ≤ b) :
    IsGoodRateFunction (fun x ↦ poissonRate x b) := by
  let r : ℝ≥0 := Real.toNNReal b
  have hm : AEMeasurable (Nat.cast : ℕ → ℝ) (poissonMeasure r) :=
    Measurable.of_discrete.aemeasurable
  have heq : (fun x ↦ poissonRate x b) = cramerRate id Po(ℝ, r) := by
    funext x
    rw [← Real.coe_toNNReal b hb, ← cramerRate_natCast_poissonMeasure]
    exact (congrFun (cramerRate_id_map hm) x).symm
  rw [heq]
  exact isGoodRateFunction_cramerRate (by
    rw [show (id : ℝ → ℝ) = fun y ↦ y from rfl, integrableExpSet_id_map_cast_poissonMeasure]; simp)

/-! ### 2. The Skellam bidirectional Poisson difference rate function -/

/-- The **Skellam (bidirectional Poisson difference) rate function**
$\Gamma_{\lambda_1,\lambda_2}(j) \in [0, \infty]$. -/
def skellamRate (lam₁ lam₂ j : ℝ) : ℝ≥0∞ :=
  if 0 ≤ lam₁ ∧ 0 ≤ lam₂ then
    ⨅ q : {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 - p.2 = j},
      poissonRate q.1.1 lam₁ + poissonRate q.1.2 lam₂
  else ∞

/-- Definitional expansion of `skellamRate`. -/
theorem skellamRate_def (lam₁ lam₂ j : ℝ) :
    skellamRate lam₁ lam₂ j = if 0 ≤ lam₁ ∧ 0 ≤ lam₂ then
      ⨅ q : {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 - p.2 = j},
        poissonRate q.1.1 lam₁ + poissonRate q.1.2 lam₂ else ∞ := by rfl

/-- Infimal-convolution formula for `skellamRate` when `0 ≤ lam₁` and `0 ≤ lam₂`. -/
theorem skellamRate_of_nonneg {lam₁ lam₂ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (j : ℝ) :
    skellamRate lam₁ lam₂ j =
      ⨅ q : {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 - p.2 = j},
        poissonRate q.1.1 lam₁ + poissonRate q.1.2 lam₂ := by simp [skellamRate, h₁, h₂]

/-- `skellamRate lam₁ lam₂ j = ∞` whenever `lam₁ < 0`. -/
theorem skellamRate_eq_top_of_lt_zero_left {lam₁ : ℝ} (h₁ : lam₁ < 0) (lam₂ j : ℝ) :
    skellamRate lam₁ lam₂ j = ∞ := by simp [skellamRate, not_le_of_gt h₁]

/-- `skellamRate lam₁ lam₂ j = ∞` whenever `lam₂ < 0`. -/
theorem skellamRate_eq_top_of_lt_zero_right (lam₁ : ℝ) {lam₂ : ℝ} (h₂ : lam₂ < 0) (j : ℝ) :
    skellamRate lam₁ lam₂ j = ∞ := by simp [skellamRate, not_le_of_gt h₂]

/-- Identification of `skellamRate lam₁ lam₂` with `contractedRate` under `(q₁, q₂) ↦ q₁ - q₂`. -/
theorem contractedRate_sub_poissonRate {lam₁ lam₂ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) :
    contractedRate (fun p : ℝ × ℝ ↦ p.1 - p.2)
      (fun p ↦ poissonRate p.1 lam₁ + poissonRate p.2 lam₂) = skellamRate lam₁ lam₂ := by
  funext j
  rw [contractedRate_apply, skellamRate_of_nonneg h₁ h₂]
  refine le_antisymm (le_iInf fun q ↦ iInf₂_le q.1 q.2.2.2) (le_iInf₂ fun p hp ↦ ?_)
  change p.1 - p.2 = j at hp
  by_cases hp1 : 0 ≤ p.1
  · by_cases hp2 : 0 ≤ p.2
    · exact iInf_le (fun q : {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 - p.2 = j} ↦
        poissonRate q.1.1 lam₁ + poissonRate q.1.2 lam₂) ⟨p, hp1, hp2, hp⟩
    · simp [poissonRate_eq_top_of_lt_zero_left (lt_of_not_ge hp2)]
  · simp [poissonRate_eq_top_of_lt_zero_left (lt_of_not_ge hp1)]

/-- Exchange-reflection symmetry `skellamRate lam₂ lam₁ (-j) = skellamRate lam₁ lam₂ j`. -/
theorem skellamRate_swap (lam₁ lam₂ j : ℝ) :
    skellamRate lam₂ lam₁ (-j) = skellamRate lam₁ lam₂ j := by
  by_cases h : 0 ≤ lam₁ ∧ 0 ≤ lam₂
  · rw [skellamRate_of_nonneg h.2 h.1, skellamRate_of_nonneg h.1 h.2]
    let e : {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 - p.2 = -j} ≃
        {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 - p.2 = j} :=
      { toFun := fun q ↦ ⟨(q.1.2, q.1.1), q.2.2.1, q.2.1, by linarith [q.2.2.2]⟩
        invFun := fun q ↦ ⟨(q.1.2, q.1.1), q.2.2.1, q.2.1, by linarith [q.2.2.2]⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    exact e.iInf_congr fun _ ↦ add_comm _ _
  · have h' : ¬ (0 ≤ lam₂ ∧ 0 ≤ lam₁) := fun ⟨h2, h1⟩ ↦ h ⟨h1, h2⟩
    simp [skellamRate, h, h']

/-- Right degenerate specialization `skellamRate α 0 j = poissonRate j α` for `0 ≤ α`. -/
@[simp] theorem skellamRate_zero_right {α : ℝ} (hα : 0 ≤ α) (j : ℝ) :
    skellamRate α 0 j = poissonRate j α := by
  rw [skellamRate_of_nonneg hα le_rfl]
  rcases lt_or_ge j 0 with hj | hj
  · rw [poissonRate_eq_top_of_lt_zero_left hj, eq_top_iff]
    exact le_iInf fun q ↦ by simp [poissonRate_pos_zero (by linarith [q.2.1, q.2.2.2] : 0 < q.1.2)]
  · refine le_antisymm ((iInf_le (fun q : {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 - p.2 = j} ↦
      poissonRate q.1.1 α + poissonRate q.1.2 0) ⟨(j, 0), hj, le_rfl, sub_zero j⟩).trans (by simp))
      (le_iInf fun q ↦ ?_)
    rcases eq_or_lt_of_le q.2.2.1 with hq2 | hq2
    · simp [show q.1.1 = j by linarith [q.2.2.2], ← hq2]
    · simp [poissonRate_pos_zero hq2]

/-- Left degenerate specialization `skellamRate 0 α j = poissonRate (-j) α` for `0 ≤ α`. -/
@[simp] theorem skellamRate_zero_left {α : ℝ} (hα : 0 ≤ α) (j : ℝ) :
    skellamRate 0 α j = poissonRate (-j) α := by
  rw [← skellamRate_swap, skellamRate_zero_right hα]

private lemma skellamRate_weak_duality {lam₁ lam₂ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂)
    (j t : ℝ) :
    ENNReal.ofReal (t * j - lam₁ * (Real.exp t - 1) - lam₂ * (Real.exp (-t) - 1)) ≤
      skellamRate lam₁ lam₂ j := by
  rw [skellamRate_of_nonneg h₁ h₂]
  refine le_iInf fun q ↦ ?_
  have hlin : t * j - lam₁ * (Real.exp t - 1) - lam₂ * (Real.exp (-t) - 1) =
      (t * q.1.1 - lam₁ * (Real.exp t - 1)) + ((-t) * q.1.2 - lam₂ * (Real.exp (-t) - 1)) := by
    linarith [congrArg (t * ·) q.2.2.2]
  exact (congrArg ENNReal.ofReal hlin).le.trans (ENNReal.ofReal_add_le.trans (add_le_add
    (ofReal_mul_sub_le_poissonRate h₁ t q.1.1) (ofReal_mul_sub_le_poissonRate h₂ (-t) q.1.2)))

private lemma skellamOpt_spec {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (j : ℝ) :
    let s := Real.sqrt (j ^ 2 + 4 * lam₁ * lam₂)
    let q₁ := (j + s) / 2
    let q₂ := (-j + s) / 2
    let t₀ := Real.log (q₁ / lam₁)
    0 < q₁ ∧ 0 < q₂ ∧ lam₁ * Real.exp t₀ = q₁ ∧ lam₂ * Real.exp (-t₀) = q₂ ∧
      poissonRate q₁ lam₁ + poissonRate q₂ lam₂ =
        ENNReal.ofReal (t₀ * j - lam₁ * (Real.exp t₀ - 1) - lam₂ * (Real.exp (-t₀) - 1)) := by
  intro s q₁ q₂ t₀
  have hlt : |j| < s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg j) (by nlinarith)
  have hq₁pos : 0 < q₁ := by simp only [q₁]; linarith [neg_abs_le j]
  have hq₂pos : 0 < q₂ := by simp only [q₂]; linarith [le_abs_self j]
  have hprod : q₁ * q₂ = lam₁ * lam₂ := by
    have hsq : s ^ 2 = j ^ 2 + 4 * lam₁ * lam₂ := Real.sq_sqrt (by positivity)
    calc q₁ * q₂ = (s ^ 2 - j ^ 2) / 4 := by simp only [q₁, q₂]; ring
      _ = lam₁ * lam₂ := by linarith
  have hexp₁ : lam₁ * Real.exp t₀ = q₁ := by
    rw [Real.exp_log (div_pos hq₁pos h₁), mul_div_cancel₀ _ h₁.ne']
  have hexp₂ : lam₂ * Real.exp (-t₀) = q₂ := by
    rw [Real.exp_neg, Real.exp_log (div_pos hq₁pos h₁), inv_div]
    field_simp [hq₁pos.ne']; linarith
  have hn₁ : 0 ≤ t₀ * q₁ - lam₁ * (Real.exp t₀ - 1) := by
    have := poissonRate_real_nonneg hq₁pos h₁
    change 0 ≤ t₀ * q₁ - lam₁ * (Real.exp t₀ - 1); linarith [hexp₁]
  have hn₂ : 0 ≤ (-t₀) * q₂ - lam₂ * (Real.exp (-t₀) - 1) := by
    have hlog₂ : Real.log (q₂ / lam₂) = -t₀ := by
      rw [← hexp₂, mul_div_cancel_left₀ _ h₂.ne', Real.log_exp]
    have := poissonRate_real_nonneg hq₂pos h₂; rw [hlog₂] at this; linarith [hexp₂]
  refine ⟨hq₁pos, hq₂pos, hexp₁, hexp₂, ?_⟩
  rw [← hexp₁, poissonRate_mul_exp h₁.le, hexp₁, ← hexp₂, poissonRate_mul_exp h₂.le, hexp₂,
    ← ENNReal.ofReal_add hn₁ hn₂]
  congr 1; simp only [q₁, q₂]; ring

/-- **Exact infimal-convolution attainment of `skellamRate`** at `(q₊, q₋)`. -/
theorem skellamRate_eq_poissonRate_opt {lam₁ lam₂ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (j : ℝ) :
    skellamRate lam₁ lam₂ j =
      poissonRate ((j + Real.sqrt (j ^ 2 + 4 * lam₁ * lam₂)) / 2) lam₁ +
        poissonRate ((-j + Real.sqrt (j ^ 2 + 4 * lam₁ * lam₂)) / 2) lam₂ := by
  set s := Real.sqrt (j ^ 2 + 4 * lam₁ * lam₂)
  have habs : |j| ≤ s := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  refine le_antisymm ?_ ?_
  · rw [skellamRate_of_nonneg h₁ h₂]
    exact iInf_le (fun q : {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 - p.2 = j} ↦
      poissonRate q.1.1 lam₁ + poissonRate q.1.2 lam₂)
      ⟨((j + s) / 2, (-j + s) / 2), by linarith [neg_abs_le j], by linarith [le_abs_self j],
        by ring⟩
  · rcases eq_or_lt_of_le h₁ with rfl | h₁pos
    · rw [skellamRate_zero_left h₂]
      have hs : s = |j| := by simp [s, Real.sqrt_sq_eq_abs]
      rcases le_or_gt j 0 with hj | hj
      · simp [hs, abs_of_nonpos hj, show (-j + -j) / 2 = -j by ring]
      · simp [hs, abs_of_pos hj, poissonRate_pos_zero hj,
          poissonRate_eq_top_of_lt_zero_left (neg_lt_zero.mpr hj)]
    · rcases eq_or_lt_of_le h₂ with rfl | h₂pos
      · rw [skellamRate_zero_right h₁]
        have hs : s = |j| := by simp [s, Real.sqrt_sq_eq_abs]
        rcases lt_or_ge j 0 with hj | hj
        · simp [hs, abs_of_neg hj, show (-j + -j) / 2 = -j by ring,
            poissonRate_pos_zero (neg_pos.mpr hj), poissonRate_eq_top_of_lt_zero_left hj]
        · simp [hs, abs_of_nonneg hj]
      · obtain ⟨_, _, _, _, hdual⟩ := skellamOpt_spec h₁pos h₂pos j
        exact hdual.le.trans (skellamRate_weak_duality h₁ h₂ j _)

/-- **Fenchel–Legendre dual representation of `skellamRate`** for `0 ≤ lam₁`, `0 ≤ lam₂`. -/
theorem skellamRate_eq_iSup {lam₁ lam₂ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (j : ℝ) :
    skellamRate lam₁ lam₂ j =
      ⨆ t : ℝ, ENNReal.ofReal (t * j - lam₁ * (Real.exp t - 1) - lam₂ * (Real.exp (-t) - 1)) := by
  refine le_antisymm ?_ (iSup_le (skellamRate_weak_duality h₁ h₂ j))
  rcases eq_or_lt_of_le h₂ with rfl | h₂pos
  · rw [skellamRate_zero_right h₁, poissonRate_eq_iSup h₁ j]; simp
  · rcases eq_or_lt_of_le h₁ with rfl | h₁pos
    · rw [skellamRate_zero_left h₂, poissonRate_eq_iSup h₂ (-j)]
      refine iSup_le fun t ↦ ?_
      convert le_iSup (fun s : ℝ ↦
        ENNReal.ofReal (s * j - 0 * (Real.exp s - 1) - lam₂ * (Real.exp (-s) - 1))) (-t) using 2
      ring_nf
    · obtain ⟨_, _, _, _, hdual⟩ := skellamOpt_spec h₁pos h₂pos j
      rw [skellamRate_eq_poissonRate_opt h₁ h₂ j]
      exact hdual.le.trans (le_iSup
        (fun t : ℝ ↦ ENNReal.ofReal (t * j - lam₁ * (Real.exp t - 1) - lam₂ * (Real.exp (-t) - 1)))
        _)

/-- **Logarithmic closed form of `skellamRate`** for `0 < lam₁`, `0 < lam₂`, and all `j ∈ ℝ`. -/
theorem skellamRate_of_pos_log {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (j : ℝ) :
    skellamRate lam₁ lam₂ j =
      ENNReal.ofReal
        (j * Real.log
            (j / (2 * Real.sqrt (lam₁ * lam₂)) + Real.sqrt (j ^ 2 / (4 * lam₁ * lam₂) + 1))
          - j * Real.log (Real.sqrt (lam₁ / lam₂))
          - Real.sqrt (j ^ 2 + 4 * lam₁ * lam₂) + lam₁ + lam₂) := by
  obtain ⟨hq₁pos, _, hexp₁, hexp₂, hdual⟩ := skellamOpt_spec h₁ h₂ j
  rw [skellamRate_eq_poissonRate_opt h₁.le h₂.le j, hdual]
  congr 1
  set s := Real.sqrt (j ^ 2 + 4 * lam₁ * lam₂)
  set q₁ := (j + s) / 2
  have hgpos : 0 < Real.sqrt (lam₁ * lam₂) := Real.sqrt_pos.mpr (mul_pos h₁ h₂)
  have hrpos : 0 < Real.sqrt (lam₁ / lam₂) := Real.sqrt_pos.mpr (div_pos h₁ h₂)
  have hlam₁_eq : lam₁ = Real.sqrt (lam₁ * lam₂) * Real.sqrt (lam₁ / lam₂) := by
    rw [← Real.sqrt_mul (mul_nonneg h₁.le h₂.le),
      show lam₁ * lam₂ * (lam₁ / lam₂) = lam₁ ^ 2 by field_simp [h₂.ne'], Real.sqrt_sq h₁.le]
  have hs_div : s / (2 * Real.sqrt (lam₁ * lam₂)) = Real.sqrt (j ^ 2 / (4 * lam₁ * lam₂) + 1) := by
    have hden : 0 < 2 * Real.sqrt (lam₁ * lam₂) := by positivity
    rw [← Real.sqrt_sq hden.le, ← Real.sqrt_div (by positivity)]
    congr 1
    have hsq : (2 * Real.sqrt (lam₁ * lam₂)) ^ 2 = 4 * lam₁ * lam₂ := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg h₁.le h₂.le)]; ring
    rw [hsq]; field_simp [(mul_pos h₁ h₂).ne']
  have hlog₁ : Real.log (q₁ / lam₁) =
      Real.log (j / (2 * Real.sqrt (lam₁ * lam₂)) + Real.sqrt (j ^ 2 / (4 * lam₁ * lam₂) + 1)) -
        Real.log (Real.sqrt (lam₁ / lam₂)) := by
    have hsplit : q₁ / lam₁ = (q₁ / Real.sqrt (lam₁ * lam₂)) / Real.sqrt (lam₁ / lam₂) := by
      conv_lhs => rw [hlam₁_eq]
      exact div_mul_eq_div_div _ _ _
    have hq₁_div : q₁ / Real.sqrt (lam₁ * lam₂) =
        j / (2 * Real.sqrt (lam₁ * lam₂)) + Real.sqrt (j ^ 2 / (4 * lam₁ * lam₂) + 1) := by
      rw [← hs_div]; simp only [q₁]; field_simp [hgpos.ne']
    rw [hsplit, Real.log_div (div_pos hq₁pos hgpos).ne' hrpos.ne', hq₁_div]
  have he1 : lam₁ * (Real.exp (Real.log (q₁ / lam₁)) - 1) = q₁ - lam₁ := by linarith [hexp₁]
  have he2 : lam₂ * (Real.exp (-Real.log (q₁ / lam₁)) - 1) = (-j + s) / 2 - lam₂ := by
    linarith [hexp₂]
  rw [he1, he2, hlog₁]
  simp only [q₁]; ring

/-- **Hyperbolic-inverse (`Real.arsinh`) closed form of `skellamRate`** for `0 < lam₁, lam₂`. -/
theorem skellamRate_of_pos_arsinh {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (j : ℝ) :
    skellamRate lam₁ lam₂ j =
      ENNReal.ofReal
        (j * Real.arsinh (j / (2 * Real.sqrt (lam₁ * lam₂)))
          - j * Real.log (Real.sqrt (lam₁ / lam₂))
          - Real.sqrt (j ^ 2 + 4 * lam₁ * lam₂) + lam₁ + lam₂) := by
  rw [skellamRate_of_pos_log h₁ h₂ j, Real.arsinh]
  congr 4
  have hg : (Real.sqrt (lam₁ * lam₂)) ^ 2 = lam₁ * lam₂ := Real.sq_sqrt (mul_nonneg h₁.le h₂.le)
  have hsq : (j / (2 * Real.sqrt (lam₁ * lam₂))) ^ 2 = j ^ 2 / (4 * lam₁ * lam₂) := by
    calc (j / (2 * Real.sqrt (lam₁ * lam₂))) ^ 2
        = j ^ 2 / (4 * (Real.sqrt (lam₁ * lam₂)) ^ 2) := by ring
      _ = j ^ 2 / (4 * lam₁ * lam₂) := by rw [hg]; ring
  rw [hsq, add_comm 1]

/-- Zero-argument Hellinger specialization `skellamRate lam₁ lam₂ 0 = (√lam₁ - √lam₂)^2`. -/
@[simp] theorem skellamRate_zero_arg {lam₁ lam₂ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) :
    skellamRate lam₁ lam₂ 0 = ENNReal.ofReal ((Real.sqrt lam₁ - Real.sqrt lam₂) ^ 2) := by
  rcases eq_or_lt_of_le h₁ with rfl | h₁pos
  · simp [h₂, Real.sq_sqrt h₂]
  · rcases eq_or_lt_of_le h₂ with rfl | h₂pos
    · simp [h₁, Real.sq_sqrt h₁]
    · rw [skellamRate_of_pos_arsinh h₁pos h₂pos 0]
      simp only [zero_div, Real.arsinh_zero, zero_mul, sub_zero, sq, zero_add]
      have h4 : Real.sqrt (4 * lam₁ * lam₂) = 2 * Real.sqrt lam₁ * Real.sqrt lam₂ := by
        rw [show 4 * lam₁ * lam₂ = 2 ^ 2 * (lam₁ * lam₂) by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq zero_le_two, Real.sqrt_mul h₁]; ring
      rw [h4]; congr 1
      calc 0 - 2 * Real.sqrt lam₁ * Real.sqrt lam₂ + lam₁ + lam₂
          = (Real.sqrt lam₁) ^ 2 + (Real.sqrt lam₂) ^ 2 - 2 * Real.sqrt lam₁ * Real.sqrt lam₂ := by
            rw [Real.sq_sqrt h₁, Real.sq_sqrt h₂]; ring
        _ = (Real.sqrt lam₁ - Real.sqrt lam₂) * (Real.sqrt lam₁ - Real.sqrt lam₂) := by ring

/-- Nonnegative `1`-homogeneity of `skellamRate` jointly in `(lam₁, lam₂, j)`. -/
theorem skellamRate_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (lam₁ lam₂ j : ℝ) :
    skellamRate (c * lam₁) (c * lam₂) (c * j) = ENNReal.ofReal c * skellamRate lam₁ lam₂ j := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp
  · by_cases h : 0 ≤ lam₁ ∧ 0 ≤ lam₂
    · rw [skellamRate_eq_iSup (mul_nonneg hcpos.le h.1) (mul_nonneg hcpos.le h.2),
        skellamRate_eq_iSup h.1 h.2, ENNReal.mul_iSup]
      refine iSup_congr fun t ↦ ?_
      rw [← ENNReal.ofReal_mul hcpos.le]; congr 1; ring
    · have h' : ¬ (0 ≤ c * lam₁ ∧ 0 ≤ c * lam₂) := fun ⟨h1, h2⟩ ↦
        h ⟨nonneg_of_mul_nonneg_right h1 hcpos, nonneg_of_mul_nonneg_right h2 hcpos⟩
      simp [skellamRate, h, h', ENNReal.mul_top, (ENNReal.ofReal_pos.mpr hcpos).ne']

/-- Positive `1`-homogeneity of `skellamRate` jointly in `(lam₁, lam₂, j)`. -/
theorem skellamRate_mul {c lam₁ lam₂ j : ℝ} (hc : 0 < c) :
    skellamRate (c * lam₁) (c * lam₂) (c * j) = ENNReal.ofReal c * skellamRate lam₁ lam₂ j :=
  skellamRate_mul_of_nonneg hc.le lam₁ lam₂ j

/-- Vanishing at the mean difference `skellamRate lam₁ lam₂ (lam₁ - lam₂) = 0`. -/
@[simp] theorem skellamRate_sub_self {lam₁ lam₂ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) :
    skellamRate lam₁ lam₂ (lam₁ - lam₂) = 0 := by
  rw [← nonpos_iff_eq_zero, skellamRate_of_nonneg h₁ h₂]
  exact (iInf_le (fun q : {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 - p.2 = lam₁ - lam₂} ↦
    poissonRate q.1.1 lam₁ + poissonRate q.1.2 lam₂) ⟨(lam₁, lam₂), h₁, h₂, rfl⟩).trans
    (by simp [h₁, h₂])

/-- For `0 ≤ lam₁` and `0 ≤ lam₂`, `skellamRate lam₁ lam₂ j = 0` iff `j = lam₁ - lam₂`. -/
theorem skellamRate_eq_zero_iff {lam₁ lam₂ j : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) :
    skellamRate lam₁ lam₂ j = 0 ↔ j = lam₁ - lam₂ := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact skellamRate_sub_self h₁ h₂⟩
  rw [skellamRate_eq_poissonRate_opt h₁ h₂ j, add_eq_zero,
    poissonRate_eq_zero_iff h₁, poissonRate_eq_zero_iff h₂] at h
  linarith [h.1, h.2]

/-! ### 3. Cramér identification, semicontinuity, convexity, and infimal convolution -/

/-- The univariate Cramér rate function of `skellamMeasure r₁ r₂` is `skellamRate r₁ r₂`. -/
theorem cramerRate_intCast_skellamMeasure (r₁ r₂ : ℝ≥0) (j : ℝ) :
    cramerRate (Int.cast : ℤ → ℝ) (skellamMeasure r₁ r₂) j = skellamRate (r₁ : ℝ) (r₂ : ℝ) j := by
  rw [cramerRate_def, integrableExpSet_intCast_skellamMeasure, image_univ, sSup_range,
    skellamRate_eq_iSup r₁.coe_nonneg r₂.coe_nonneg j]
  exact iSup_congr fun t ↦ by rw [cgf_intCast_skellamMeasure, sub_add_eq_sub_sub]

/-- Joint lower semicontinuity of `(lam₁, lam₂, j) ↦ skellamRate lam₁ lam₂ j` on `ℝ × ℝ × ℝ`. -/
theorem lowerSemicontinuous_skellamRate :
    LowerSemicontinuous (fun p : ℝ × ℝ × ℝ ↦ skellamRate p.1 p.2.1 p.2.2) := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ skellamRate p.1 p.2.1 p.2.2) = fun p ↦
      Set.indicator {q : ℝ × ℝ × ℝ | q.1 < 0 ∨ q.2.1 < 0} (fun _ ↦ (∞ : ℝ≥0∞)) p ⊔
        ⨆ t : ℝ, ENNReal.ofReal
          (t * p.2.2 - p.1 * (Real.exp t - 1) - p.2.1 * (Real.exp (-t) - 1)) := by
    funext ⟨lam₁, lam₂, j⟩
    by_cases h : 0 ≤ lam₁ ∧ 0 ≤ lam₂
    · have hnot : ¬ (lam₁ < 0 ∨ lam₂ < 0) := by push Not; exact h
      simp [hnot, skellamRate_eq_iSup h.1 h.2 j]
    · have hor : lam₁ < 0 ∨ lam₂ < 0 := by by_contra hc; push Not at hc; exact h hc
      simp [skellamRate, h, hor]
  rw [heq]
  refine (((isOpen_lt continuous_fst continuous_const).union
    (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const)).lowerSemicontinuous_indicator
    (y := (∞ : ℝ≥0∞)) bot_le).sup (lowerSemicontinuous_iSup fun _ ↦ ?_)
  exact (ENNReal.continuous_ofReal.comp
    (((continuous_const.mul (continuous_snd.comp continuous_snd)).sub
      (continuous_fst.mul continuous_const)).sub
      ((continuous_fst.comp continuous_snd).mul continuous_const))).lowerSemicontinuous

/-- Lower semicontinuity of `j ↦ skellamRate lam₁ lam₂ j` on `ℝ`. -/
theorem lowerSemicontinuous_skellamRate_arg (lam₁ lam₂ : ℝ) :
    LowerSemicontinuous (skellamRate lam₁ lam₂) :=
  lowerSemicontinuous_skellamRate.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))

/-- Joint convexity of `(lam₁, lam₂, j) ↦ skellamRate lam₁ lam₂ j`. -/
theorem skellamRate_combo_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (lam₁ lam₂ j mu₁ mu₂ k : ℝ) :
    skellamRate (u * lam₁ + v * mu₁) (u * lam₂ + v * mu₂) (u * j + v * k) ≤
      ENNReal.ofReal u * skellamRate lam₁ lam₂ j + ENNReal.ofReal v * skellamRate mu₁ mu₂ k := by
  rcases eq_or_lt_of_le hu with rfl | hupos
  · obtain rfl : v = 1 := by linarith
    simp
  · rcases eq_or_lt_of_le hv with rfl | hvpos
    · obtain rfl : u = 1 := by linarith
      simp
    · by_cases hlam : 0 ≤ lam₁ ∧ 0 ≤ lam₂
      · by_cases hmu : 0 ≤ mu₁ ∧ 0 ≤ mu₂
        · rw [skellamRate_eq_iSup (add_nonneg (mul_nonneg hu hlam.1) (mul_nonneg hv hmu.1))
            (add_nonneg (mul_nonneg hu hlam.2) (mul_nonneg hv hmu.2))]
          refine iSup_le fun t ↦ ?_
          rw [show t * (u * j + v * k) - (u * lam₁ + v * mu₁) * (Real.exp t - 1) -
            (u * lam₂ + v * mu₂) * (Real.exp (-t) - 1) =
            u * (t * j - lam₁ * (Real.exp t - 1) - lam₂ * (Real.exp (-t) - 1)) +
            v * (t * k - mu₁ * (Real.exp t - 1) - mu₂ * (Real.exp (-t) - 1)) by ring]
          refine ENNReal.ofReal_add_le.trans ?_
          rw [ENNReal.ofReal_mul hu, ENNReal.ofReal_mul hv]
          exact add_le_add (by gcongr; exact skellamRate_weak_duality hlam.1 hlam.2 j t)
            (by gcongr; exact skellamRate_weak_duality hmu.1 hmu.2 k t)
        · simp [skellamRate, hmu, ENNReal.mul_top, (ENNReal.ofReal_pos.mpr hvpos).ne']
      · simp [skellamRate, hlam, ENNReal.mul_top, (ENNReal.ofReal_pos.mpr hupos).ne']

/-- Convexity of `(lam₁, lam₂) ↦ skellamRate lam₁ lam₂ j` for fixed `j`. -/
theorem skellamRate_params_combo_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (lam₁ lam₂ mu₁ mu₂ j : ℝ) :
    skellamRate (u * lam₁ + v * mu₁) (u * lam₂ + v * mu₂) j ≤
      ENNReal.ofReal u * skellamRate lam₁ lam₂ j + ENNReal.ofReal v * skellamRate mu₁ mu₂ j := by
  simpa [← add_mul, huv] using skellamRate_combo_le hu hv huv lam₁ lam₂ j mu₁ mu₂ j

/-- Convexity of `j ↦ skellamRate lam₁ lam₂ j` for fixed `(lam₁, lam₂)`. -/
theorem skellamRate_arg_combo_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (lam₁ lam₂ j k : ℝ) :
    skellamRate lam₁ lam₂ (u * j + v * k) ≤
      ENNReal.ofReal u * skellamRate lam₁ lam₂ j + ENNReal.ofReal v * skellamRate lam₁ lam₂ k := by
  simpa [← add_mul, huv] using skellamRate_combo_le hu hv huv lam₁ lam₂ j lam₁ lam₂ k

/-- For all `0 ≤ lam₁` and `0 ≤ lam₂`, `skellamRate lam₁ lam₂` is a good rate function on `ℝ`. -/
theorem isGoodRateFunction_skellamRate {lam₁ lam₂ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) :
    IsGoodRateFunction (skellamRate lam₁ lam₂) := by
  have heq : skellamRate lam₁ lam₂ =
      cramerRate (Int.cast : ℤ → ℝ) (skellamMeasure (Real.toNNReal lam₁) (Real.toNNReal lam₂)) := by
    funext j
    rw [cramerRate_intCast_skellamMeasure, Real.coe_toNNReal lam₁ h₁, Real.coe_toNNReal lam₂ h₂]
  rw [heq]
  exact isGoodRateFunction_cramerRate (by rw [integrableExpSet_intCast_skellamMeasure]; simp)

private lemma poissonRate_infConv_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℝ) :
    (⨅ p : {q : ℝ × ℝ // q.1 + q.2 = j}, poissonRate p.1.1 a + poissonRate p.1.2 b) =
      poissonRate j (a + b) := by
  refine le_antisymm ?_ (le_iInf fun p ↦ ?_)
  · rcases lt_or_ge j 0 with hj | hj
    · simp [poissonRate_eq_top_of_lt_zero_left hj]
    · rcases eq_or_lt_of_le (add_nonneg ha hb) with hab | hab
      · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩
        rcases eq_or_lt_of_le hj with rfl | hjpos
        · exact (iInf_le (fun p : {q : ℝ × ℝ // q.1 + q.2 = 0} ↦
            poissonRate p.1.1 0 + poissonRate p.1.2 0) ⟨(0, 0), add_zero 0⟩).trans (by simp)
        · simp [poissonRate_pos_zero hjpos]
      · let θ := a / (a + b)
        have hθ0 : 0 ≤ θ := div_nonneg ha hab.le
        have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) hab.le)
        have h1 : poissonRate (θ * j) a = ENNReal.ofReal θ * poissonRate j (a + b) := by
          have h := poissonRate_mul_of_nonneg hθ0 j (a + b)
          rwa [div_mul_cancel₀ a hab.ne'] at h
        have h2 : poissonRate ((1 - θ) * j) b = ENNReal.ofReal (1 - θ) * poissonRate j (a + b) := by
          have h := poissonRate_mul_of_nonneg hθ1 j (a + b)
          rwa [show (1 - θ) * (a + b) = b by
            have := div_mul_cancel₀ a hab.ne'; simp only [θ]; linarith] at h
        refine (iInf_le (fun p : {q : ℝ × ℝ // q.1 + q.2 = j} ↦
          poissonRate p.1.1 a + poissonRate p.1.2 b) ⟨(θ * j, (1 - θ) * j), by ring⟩).trans ?_
        dsimp only
        rw [h1, h2, ← add_mul, ← ENNReal.ofReal_add hθ0 hθ1, add_sub_cancel, ENNReal.ofReal_one,
          one_mul]
  · rw [poissonRate_eq_iSup (add_nonneg ha hb)]
    refine iSup_le fun t ↦ ?_
    have hlin : t * j - (a + b) * (Real.exp t - 1) =
        (t * p.1.1 - a * (Real.exp t - 1)) + (t * p.1.2 - b * (Real.exp t - 1)) := by
      linarith [congrArg (t * ·) p.2]
    exact (congrArg ENNReal.ofReal hlin).le.trans (ENNReal.ofReal_add_le.trans (add_le_add
      (ofReal_mul_sub_le_poissonRate ha t p.1.1) (ofReal_mul_sub_le_poissonRate hb t p.1.2)))

/-- **Infimal convolution / parallel additivity of `skellamRate`** for nonnegative rates. -/
theorem skellamRate_infConv_eq {lam₁ lam₂ mu₁ mu₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hmu₁ : 0 ≤ mu₁) (hmu₂ : 0 ≤ mu₂) (j : ℝ) :
    (⨅ p : {q : ℝ × ℝ // q.1 + q.2 = j},
      (skellamRate lam₁ lam₂ p.1.1 + skellamRate mu₁ mu₂ p.1.2)) =
      skellamRate (lam₁ + mu₁) (lam₂ + mu₂) j := by
  refine le_antisymm ?_ (le_iInf fun p ↦ ?_)
  · rcases eq_or_lt_of_le (add_nonneg hlam₂ hmu₂) with hsum₂ | hsum₂
    · obtain ⟨rfl, rfl⟩ : lam₂ = 0 ∧ mu₂ = 0 := ⟨by linarith, by linarith⟩
      simp only [skellamRate_zero_right hlam₁, skellamRate_zero_right hmu₁, add_zero,
        skellamRate_zero_right (add_nonneg hlam₁ hmu₁)]
      exact (poissonRate_infConv_eq hlam₁ hmu₁ j).le
    · rcases eq_or_lt_of_le (add_nonneg hlam₁ hmu₁) with hsum₁ | hsum₁
      · obtain ⟨rfl, rfl⟩ : lam₁ = 0 ∧ mu₁ = 0 := ⟨by linarith, by linarith⟩
        simp only [zero_add, skellamRate_zero_left hlam₂, skellamRate_zero_left hmu₂,
          skellamRate_zero_left (add_nonneg hlam₂ hmu₂), ← poissonRate_infConv_eq hlam₂ hmu₂ (-j)]
        let e : {q : ℝ × ℝ // q.1 + q.2 = -j} ≃ {q : ℝ × ℝ // q.1 + q.2 = j} :=
          { toFun := fun q ↦ ⟨(-q.1.1, -q.1.2), by linarith [q.2]⟩
            invFun := fun q ↦ ⟨(-q.1.1, -q.1.2), by linarith [q.2]⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
            right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }
        exact (e.iInf_congr fun q ↦ by simp [e]).symm.le
      · obtain ⟨_, _, hexp₁, hexp₂, hdual⟩ := skellamOpt_spec hsum₁ hsum₂ j
        set t₀ := Real.log (((j + Real.sqrt (j ^ 2 + 4 * (lam₁ + mu₁) * (lam₂ + mu₂))) / 2) /
          (lam₁ + mu₁))
        let j₁ := lam₁ * Real.exp t₀ - lam₂ * Real.exp (-t₀)
        let j₂ := mu₁ * Real.exp t₀ - mu₂ * Real.exp (-t₀)
        have hj_add : j₁ + j₂ = j := by
          calc j₁ + j₂ = (lam₁ + mu₁) * Real.exp t₀ - (lam₂ + mu₂) * Real.exp (-t₀) := by
                simp only [j₁, j₂]; ring
            _ = j := by rw [hexp₁, hexp₂]; ring
        have hterm (b : ℝ) (hb : 0 ≤ b) (t : ℝ) :
            0 ≤ t * (b * Real.exp t) - b * (Real.exp t - 1) := by
          rcases eq_or_lt_of_le hb with rfl | hbpos
          · simp
          · have h := poissonRate_real_nonneg (mul_pos hbpos (Real.exp_pos t)) hbpos
            rw [mul_div_cancel_left₀ _ hbpos.ne', Real.log_exp] at h; linarith
        have hb1 : skellamRate lam₁ lam₂ j₁ ≤
            poissonRate (lam₁ * Real.exp t₀) lam₁ + poissonRate (lam₂ * Real.exp (-t₀)) lam₂ := by
          rw [skellamRate_of_nonneg hlam₁ hlam₂]
          exact iInf_le (fun q : {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 - p.2 = j₁} ↦
            poissonRate q.1.1 lam₁ + poissonRate q.1.2 lam₂)
            ⟨(lam₁ * Real.exp t₀, lam₂ * Real.exp (-t₀)), mul_nonneg hlam₁ (Real.exp_nonneg _),
              mul_nonneg hlam₂ (Real.exp_nonneg _), rfl⟩
        have hb2 : skellamRate mu₁ mu₂ j₂ ≤
            poissonRate (mu₁ * Real.exp t₀) mu₁ + poissonRate (mu₂ * Real.exp (-t₀)) mu₂ := by
          rw [skellamRate_of_nonneg hmu₁ hmu₂]
          exact iInf_le (fun q : {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 - p.2 = j₂} ↦
            poissonRate q.1.1 mu₁ + poissonRate q.1.2 mu₂)
            ⟨(mu₁ * Real.exp t₀, mu₂ * Real.exp (-t₀)), mul_nonneg hmu₁ (Real.exp_nonneg _),
              mul_nonneg hmu₂ (Real.exp_nonneg _), rfl⟩
        refine (iInf_le (fun p : {q : ℝ × ℝ // q.1 + q.2 = j} ↦
          skellamRate lam₁ lam₂ p.1.1 + skellamRate mu₁ mu₂ p.1.2) ⟨(j₁, j₂), hj_add⟩).trans
          ((add_le_add hb1 hb2).trans ?_)
        rw [poissonRate_mul_exp hlam₁, poissonRate_mul_exp hlam₂, poissonRate_mul_exp hmu₁,
          poissonRate_mul_exp hmu₂,
          ← ENNReal.ofReal_add (hterm lam₁ hlam₁ t₀) (hterm lam₂ hlam₂ (-t₀)),
          ← ENNReal.ofReal_add (hterm mu₁ hmu₁ t₀) (hterm mu₂ hmu₂ (-t₀)),
          ← ENNReal.ofReal_add (add_nonneg (hterm lam₁ hlam₁ t₀) (hterm lam₂ hlam₂ (-t₀)))
            (add_nonneg (hterm mu₁ hmu₁ t₀) (hterm mu₂ hmu₂ (-t₀))),
          skellamRate_eq_poissonRate_opt hsum₁.le hsum₂.le j, hdual]
        exact le_of_eq (congrArg ENNReal.ofReal (by rw [← hj_add]; simp only [j₁, j₂]; ring))
  · rw [skellamRate_eq_iSup (add_nonneg hlam₁ hmu₁) (add_nonneg hlam₂ hmu₂)]
    refine iSup_le fun t ↦ ?_
    have hlin : t * j - (lam₁ + mu₁) * (Real.exp t - 1) - (lam₂ + mu₂) * (Real.exp (-t) - 1) =
        (t * p.1.1 - lam₁ * (Real.exp t - 1) - lam₂ * (Real.exp (-t) - 1)) +
        (t * p.1.2 - mu₁ * (Real.exp t - 1) - mu₂ * (Real.exp (-t) - 1)) := by
      linarith [congrArg (t * ·) p.2]
    exact (congrArg ENNReal.ofReal hlin).le.trans (ENNReal.ofReal_add_le.trans (add_le_add
      (skellamRate_weak_duality hlam₁ hlam₂ p.1.1 t) (skellamRate_weak_duality hmu₁ hmu₂ p.1.2 t)))

/-- Contraction-rate form of parallel Skellam additivity under `(q₁, q₂) ↦ q₁ + q₂`. -/
theorem contractedRate_add_skellamRate {lam₁ lam₂ mu₁ mu₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hmu₁ : 0 ≤ mu₁) (hmu₂ : 0 ≤ mu₂) :
    contractedRate (fun q : ℝ × ℝ ↦ q.1 + q.2)
      (fun q ↦ skellamRate lam₁ lam₂ q.1 + skellamRate mu₁ mu₂ q.2) =
      skellamRate (lam₁ + mu₁) (lam₂ + mu₂) := by
  funext j
  rw [contractedRate_apply, ← skellamRate_infConv_eq hlam₁ hlam₂ hmu₁ hmu₂ j]
  exact le_antisymm (le_iInf fun p ↦ iInf₂_le p.1 p.2)
    (le_iInf₂ fun q hq ↦ iInf_le (fun p : {q : ℝ × ℝ // q.1 + q.2 = j} ↦
      skellamRate lam₁ lam₂ p.1.1 + skellamRate mu₁ mu₂ p.1.2) ⟨q, hq⟩)

/-! ### 4. Discrete-time and continuous-speed Poisson and Skellam LDPs -/

/-- **Discrete-time Skellam empirical-mean LDP** for i.i.d. `skellamMeasure r₁ r₂` variables. -/
theorem hasLDP_skellam_empiricalMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℤ} {r₁ r₂ : ℝ≥0}
    (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) (skellamMeasure r₁ r₂) P) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ P.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), (X k ω : ℝ)))
      (skellamRate (r₁ : ℝ) (r₂ : ℝ)) := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ (X k ω : ℝ)
  have hmcast : Measurable (Int.cast : ℤ → ℝ) := Measurable.of_discrete
  have hindepY : iIndepFun Y P := hindep.comp (fun _ ↦ Int.cast) (fun _ ↦ hmcast)
  have hmapY (k : ℕ) : P.map (Y k) = (skellamMeasure r₁ r₂).map (Int.cast : ℤ → ℝ) := by
    rw [← (hlaw k).map_eq, AEMeasurable.map_map_of_aemeasurable hmcast.aemeasurable
      (hlaw k).aemeasurable]; rfl
  have hidentY (k : ℕ) : IdentDistrib (Y k) (Y 0) P P :=
    ⟨hmcast.comp_aemeasurable (hlaw k).aemeasurable,
      hmcast.comp_aemeasurable (hlaw 0).aemeasurable, by rw [hmapY k, hmapY 0]⟩
  have hexp (t : ℝ) : Integrable (fun ω ↦ Real.exp (t * Y 0 ω)) P := by
    have hint := integrable_exp_mul_intCast_skellamMeasure r₁ r₂ t
    rw [← (hlaw 0).map_eq] at hint
    exact (integrable_map_measure hint.aestronglyMeasurable (hlaw 0).aemeasurable).mp hint
  have hrate : cramerRate (Y 0) P = skellamRate (r₁ : ℝ) (r₂ : ℝ) := by
    funext j
    have hY0 : cramerRate id (P.map (Y 0)) j = cramerRate (Y 0) P j :=
      congrFun (cramerRate_id_map (hmcast.comp_aemeasurable (hlaw 0).aemeasurable)) j
    have hS : cramerRate id ((skellamMeasure r₁ r₂).map (Int.cast : ℤ → ℝ)) j =
        cramerRate (Int.cast : ℤ → ℝ) (skellamMeasure r₁ r₂) j :=
      congrFun (cramerRate_id_map hmcast.aemeasurable) j
    rw [← cramerRate_intCast_skellamMeasure r₁ r₂ j, ← hY0, hmapY 0, hS]
  exact hrate ▸ hasLDP_empiricalMean_of_forall_integrable_exp hindepY hidentY hexp

private lemma hasLaw_sum_range_skellam (r₁ r₂ : ℝ≥0) :
    ∀ n : ℕ, HasLaw (fun ω : ℕ → ℤ ↦ ∑ k ∈ Finset.range (n + 1), ω k)
      (skellamMeasure (((n + 1 : ℕ) : ℝ≥0) * r₁) (((n + 1 : ℕ) : ℝ≥0) * r₂))
      (Measure.infinitePi fun _ : ℕ ↦ skellamMeasure r₁ r₂)
  | 0 => by
      simpa using (⟨(measurable_pi_apply 0).aemeasurable,
        Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ skellamMeasure r₁ r₂) 0⟩ :
        HasLaw (fun ω : ℕ → ℤ ↦ ω 0) (skellamMeasure r₁ r₂) _)
  | n + 1 => by
      let P : Measure (ℕ → ℤ) := Measure.infinitePi fun _ : ℕ ↦ skellamMeasure r₁ r₂
      have hmap (k : ℕ) : P.map (fun ω ↦ ω k) = skellamMeasure r₁ r₂ :=
        Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ skellamMeasure r₁ r₂) k
      have hindep : iIndepFun (fun k (ω : ℕ → ℤ) ↦ ω k) P := by
        rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k ↦ measurable_pi_apply k)]; simp [P, hmap]
      have hind_sum : IndepFun (fun ω : ℕ → ℤ ↦ ∑ k ∈ Finset.range (n + 1), ω k)
          (fun ω : ℕ → ℤ ↦ ω (n + 1)) P := by
        have h := hindep.indepFun_finsetSum_of_notMem (s := Finset.range (n + 1)) (i := n + 1)
          (fun k ↦ measurable_pi_apply k) Finset.notMem_range_self
        convert h using 1; funext ω; simp
      have hadd := hind_sum.hasLaw_add_skellamMeasure (hasLaw_sum_range_skellam r₁ r₂ n)
        ⟨(measurable_pi_apply (n + 1)).aemeasurable, hmap (n + 1)⟩
      rw [show ((n + 1 : ℕ) : ℝ≥0) * r₁ + r₁ = ((n + 1 + 1 : ℕ) : ℝ≥0) * r₁ by push_cast; ring,
        show ((n + 1 : ℕ) : ℝ≥0) * r₂ + r₂ = ((n + 1 + 1 : ℕ) : ℝ≥0) * r₂ by push_cast; ring]
        at hadd
      simpa [Finset.sum_range_succ, Pi.add_def] using hadd

/-- Discrete-speed `HasLDP` for rescaled integer-parameter `skellamMeasure`. -/
theorem hasLDP_skellamMeasure_nat (r₁ r₂ : ℝ≥0) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ (skellamMeasure (((n + 1 : ℕ) : ℝ≥0) * r₁) (((n + 1 : ℕ) : ℝ≥0) * r₂)).map
        (fun k : ℤ ↦ ((n + 1 : ℝ))⁻¹ * (k : ℝ)))
      (skellamRate (r₁ : ℝ) (r₂ : ℝ)) := by
  let P : Measure (ℕ → ℤ) := Measure.infinitePi fun _ : ℕ ↦ skellamMeasure r₁ r₂
  let X : ℕ → (ℕ → ℤ) → ℤ := fun k ω ↦ ω k
  have hmap (k : ℕ) : P.map (X k) = skellamMeasure r₁ r₂ :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ skellamMeasure r₁ r₂) k
  have hindep : iIndepFun X P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k ↦ measurable_pi_apply k)]; simp [P, X, hmap]
  convert hasLDP_skellam_empiricalMean hindep
    (fun k ↦ ⟨(measurable_pi_apply k).aemeasurable, hmap k⟩) using 1
  funext n
  rw [← (hasLaw_sum_range_skellam r₁ r₂ n).map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext ω; simp [X, Int.cast_sum]

private lemma hasLDP_congr_eventually {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ₁ μ₂ : ℝ → Measure X} {I : X → ℝ≥0∞} (hev : μ₁ =ᶠ[atTop] μ₂)
    (h : HasLDP atTop invSpeedReal μ₁ I) : HasLDP atTop invSpeedReal μ₂ I :=
  ⟨h.lowerSemicontinuous,
    fun G hG ↦ (h.lower_bound G hG).trans_eq
      (liminf_congr (hev.mono fun T hμ ↦ congrArg (fun ν : Measure X ↦
        ((invSpeedReal T : ℝ) : EReal) * ENNReal.log (ν G)) hμ)),
    fun F hF ↦ (limsup_congr (hev.mono fun T hμ ↦ congrArg (fun ν : Measure X ↦
      ((invSpeedReal T : ℝ) : EReal) * ENNReal.log (ν F)) hμ)).symm.trans_le
      (h.upper_bound F hF)⟩

private lemma hasLDP_invSpeedReal_of_nat {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {ν : ℕ → Measure X} [∀ n, IsProbabilityMeasure (ν n)] {I : X → ℝ≥0∞}
    (h : HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) ν I) :
    HasLDP atTop invSpeedReal (fun T : ℝ ↦ ν (⌊T⌋₊ - 1)) I where
  lowerSemicontinuous := h.lowerSemicontinuous
  lower_bound G hG := by
    refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    have hnonpos : -((⨅ x ∈ G, I x : ℝ≥0∞) : EReal) ≤ 0 :=
      EReal.neg_le_zero.mpr (EReal.coe_ennreal_nonneg _)
    induction y using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd (hy.trans_le hnonpos) not_top_lt
    | coe z =>
      obtain ⟨y', hzy', hy'⟩ := exists_between hy
      induction y' using EReal.rec with
      | bot => exact absurd hzy' not_lt_bot
      | top => exact absurd (hy'.trans_le hnonpos) not_top_lt
      | coe w =>
        have hw0 : w < 0 := EReal.coe_lt_coe_iff.1 (hy'.trans_le hnonpos)
        obtain ⟨N, hN⟩ := eventually_atTop.mp
          (eventually_lt_of_lt_liminf (hy'.trans_le (h.lower_bound G hG)))
        refine coe_le_liminf_mul_ennrealLog_of_eventually_exp_le eventually_invSpeedReal_pos ?_
        filter_upwards [eventually_ge_atTop (((N + 1 : ℕ) : ℝ))] with T hT
        have hfl : N + 1 ≤ ⌊T⌋₊ := Nat.le_floor hT
        have hfl1 : 1 ≤ ⌊T⌋₊ := by omega
        have hepos : (0 : ℝ≥0) < ((((⌊T⌋₊ - 1 : ℕ) : ℝ≥0) + 1))⁻¹ := inv_pos.mpr (by positivity)
        have hstep := (coe_le_mul_ennrealLog_iff hepos).mp (hN (⌊T⌋₊ - 1) (by omega)).le
        refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) hstep
        have hT0 : 0 ≤ T := le_trans (by positivity) hT
        rw [coe_invSpeedReal_of_nonneg hT0, div_inv_eq_mul, NNReal.coe_inv, div_inv_eq_mul,
          show ((((⌊T⌋₊ - 1 : ℕ) : ℝ≥0) + 1 : ℝ≥0) : ℝ) = (⌊T⌋₊ : ℝ) by
            exact_mod_cast Nat.sub_add_cancel hfl1]
        nlinarith [EReal.coe_lt_coe_iff.1 hzy', Nat.floor_le hT0]
  upper_bound F hF := by
    refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
    rcases le_or_gt 0 z with hz0 | hzn
    · refine limsup_le_of_le (h := (eventually_gt_atTop (0 : ℝ)).mono fun T _ ↦ ?_)
      have hlog : ENNReal.log (ν (⌊T⌋₊ - 1) F) ≤ 0 := by
        simpa using ENNReal.log_monotone (prob_le_one (μ := ν (⌊T⌋₊ - 1)) (s := F))
      exact (mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (invSpeedReal T).2) hlog).trans
        (EReal.coe_nonneg.2 hz0)
    · obtain ⟨y, hy, hyz⟩ := exists_between hz
      induction y using EReal.rec with
      | bot => exact absurd hy not_lt_bot
      | top => exact absurd hyz not_top_lt
      | coe w =>
        have hwz : w < z := EReal.coe_lt_coe_iff.1 hyz
        have hw0 : w < 0 := hwz.trans hzn
        have h1sub : 0 < 1 - z / w := sub_pos.mpr ((div_lt_one_of_neg hw0).mpr hwz)
        obtain ⟨N, hN⟩ := eventually_atTop.mp
          (eventually_lt_of_limsup_lt ((h.upper_bound F hF).trans_lt hy))
        refine limsup_mul_ennrealLog_le_of_eventually_le_exp eventually_invSpeedReal_pos ?_
        filter_upwards [eventually_gt_atTop (max ((N + 1 : ℕ) : ℝ) (1 - z / w)⁻¹)] with T hT
        have hTN : ((N + 1 : ℕ) : ℝ) < T := lt_of_le_of_lt (le_max_left _ _) hT
        have hfl : N + 1 ≤ ⌊T⌋₊ := Nat.le_floor hTN.le
        have hfl1 : 1 ≤ ⌊T⌋₊ := by omega
        have hepos : (0 : ℝ≥0) < ((((⌊T⌋₊ - 1 : ℕ) : ℝ≥0) + 1))⁻¹ := inv_pos.mpr (by positivity)
        have hstep := (mul_ennrealLog_le_coe_iff hepos).mp (hN (⌊T⌋₊ - 1) (by omega)).le
        refine hstep.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
        rw [coe_invSpeedReal_of_nonneg (le_trans (by positivity) hTN.le), div_inv_eq_mul,
          NNReal.coe_inv, div_inv_eq_mul,
          show ((((⌊T⌋₊ - 1 : ℕ) : ℝ≥0) + 1 : ℝ≥0) : ℝ) = (⌊T⌋₊ : ℝ) by
            exact_mod_cast Nat.sub_add_cancel hfl1]
        have hmul : 1 < T * (1 - z / w) :=
          (inv_lt_iff_one_lt_mul₀ h1sub).mp (lt_of_le_of_lt (le_max_right _ _) hT)
        have hzwT : T * (z / w) < (⌊T⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one T]
        have hw_cancel : w * (T * (z / w)) = z * T := by field_simp [hw0.ne]
        linarith [mul_lt_mul_of_neg_left hzwT hw0]

private lemma skellamMeasure_abs_ge_le (s₁ s₂ : ℝ≥0) {θ A : ℝ} (hθ : 0 < θ) :
    skellamMeasure s₁ s₂ {k : ℤ | A ≤ |(k : ℝ)|} ≤
      ENNReal.ofReal (Real.exp (Real.log 2 - θ * A + ((s₁ : ℝ) + s₂) * Real.exp θ)) := by
  let μ := skellamMeasure s₁ s₂
  have hi1 := integrable_exp_mul_intCast_skellamMeasure s₁ s₂ θ
  have hi2 := integrable_exp_mul_intCast_skellamMeasure s₁ s₂ (-θ)
  have hmeas : MeasurableSet {k : ℤ | A ≤ |(k : ℝ)|} := .of_discrete
  have hle_int : ∫ k : ℤ, Set.indicator {k : ℤ | A ≤ |(k : ℝ)|} (fun _ ↦ Real.exp (θ * A)) k ∂μ ≤
      ∫ k : ℤ, (Real.exp (θ * (k : ℝ)) + Real.exp ((-θ) * (k : ℝ))) ∂μ :=
    integral_mono ((integrable_const (Real.exp (θ * A))).indicator hmeas) (hi1.add hi2) fun k ↦ by
      by_cases hk : A ≤ |(k : ℝ)|
      · simp only [Set.mem_ofPred_eq, hk, Set.indicator_of_mem]
        rcases le_abs.mp hk with hk1 | hk2
        · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_add_of_nonneg_right (by positivity))
        · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_add_of_nonneg_left (by positivity))
      · simp only [Set.mem_ofPred_eq, hk, not_false_eq_true, Set.indicator_of_notMem]; positivity
  rw [integral_indicator_const _ hmeas, smul_eq_mul, integral_add hi1 hi2] at hle_int
  have hmgf (t : ℝ) (ht : |t| = θ) :
      (∫ k : ℤ, Real.exp (t * (k : ℝ)) ∂μ) ≤ Real.exp (((s₁ : ℝ) + s₂) * Real.exp θ) := by
    change mgf (Int.cast : ℤ → ℝ) μ t ≤ _
    rw [mgf_intCast_skellamMeasure]
    refine Real.exp_le_exp.mpr ?_
    rcases abs_cases t with ⟨hpos, ht0⟩ | ⟨hneg, ht0⟩
    · rw [← ht, hpos]
      have : Real.exp (-t) - 1 ≤ 0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith))
      nlinarith [NNReal.coe_nonneg s₁, NNReal.coe_nonneg s₂, Real.exp_pos t]
    · rw [← ht, hneg]
      have : Real.exp t - 1 ≤ 0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith))
      nlinarith [NNReal.coe_nonneg s₁, NNReal.coe_nonneg s₂, Real.exp_pos (-t)]
  have hb1 := hmgf θ (abs_of_pos hθ)
  have hb2 := hmgf (-θ) (by rw [abs_neg, abs_of_pos hθ])
  have hsum : μ.real {k : ℤ | A ≤ |(k : ℝ)|} * Real.exp (θ * A) ≤
      Real.exp (Real.log 2 + ((s₁ : ℝ) + s₂) * Real.exp θ) := by
    rw [Real.exp_add, Real.exp_log zero_lt_two]; linarith
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (Real.exp_pos (θ * A))).mpr hsum |>.trans_eq ?_)
  rw [← Real.exp_sub]; congr 1; ring

/-- **Continuous-speed Skellam LDP** as `T → +∞` with speed `invSpeedReal`. -/
theorem hasLDP_skellamMeasure_invSpeedReal (r₁ r₂ : ℝ≥0) :
    HasLDP atTop invSpeedReal
      (fun T : ℝ ↦ (skellamMeasure (Real.toNNReal (T * r₁)) (Real.toNNReal (T * r₂))).map
        (fun k : ℤ ↦ (k : ℝ) / T))
      (skellamRate (r₁ : ℝ) (r₂ : ℝ)) := by
  let m : ℝ → ℕ := fun T ↦ ⌊T⌋₊ - 1 + 1
  let d : ℝ → ℝ≥0 := fun T ↦ Real.toNNReal (T - (m T : ℝ))
  let P : ℝ → Measure (ℤ × ℤ) := fun T ↦
    (skellamMeasure ((m T : ℝ≥0) * r₁) ((m T : ℝ≥0) * r₂)).prod
      (skellamMeasure (d T * r₁) (d T * r₂))
  let Y : ℝ → ℤ × ℤ → ℝ := fun T z ↦ ((m T : ℝ))⁻¹ * (z.1 : ℝ)
  let Z : ℝ → ℤ × ℤ → ℝ := fun T z ↦ ((z.1 + z.2 : ℤ) : ℝ) / T
  have hm_spec {T : ℝ} (hT : 1 ≤ T) : (m T : ℝ) = (⌊T⌋₊ : ℝ) ∧ 0 < (m T : ℝ) ∧ (m T : ℝ) ≤ T := by
    have hfl1 : (1 : ℕ) ≤ ⌊T⌋₊ := Nat.le_floor (by exact_mod_cast hT)
    have heq : (m T : ℝ) = (⌊T⌋₊ : ℝ) := by exact_mod_cast Nat.sub_add_cancel hfl1
    exact ⟨heq, by rw [heq]; exact_mod_cast hfl1, heq ▸ Nat.floor_le (by linarith)⟩
  have hY_ldp : HasLDP atTop invSpeedReal (fun T ↦ (P T).map (Y T))
      (skellamRate (r₁ : ℝ) (r₂ : ℝ)) := by
    convert hasLDP_invSpeedReal_of_nat (hasLDP_skellamMeasure_nat r₁ r₂) using 1
    funext T
    change ((P T).map ((fun k : ℤ ↦ ((m T : ℝ))⁻¹ * (k : ℝ)) ∘ Prod.fst)) = _
    rw [← Measure.map_map (by fun_prop) measurable_fst]; simp [P, m, Measure.map_fst_prod]
  have heq : AreExponentiallyEquivalent atTop invSpeedReal P Y Z := by
    rw [areExponentiallyEquivalent_def]
    intro ε hε
    rw [eq_bot_iff]
    refine EReal.le_of_forall_lt_iff_le.1 fun M _ ↦ ?_
    have hsub (T : ℝ) (hT : 1 ≤ T) :
        P T {z : ℤ × ℤ | ε < dist (Y T z) (Z T z)} ≤
          skellamMeasure ((m T : ℝ≥0) * r₁) ((m T : ℝ≥0) * r₂)
            {k : ℤ | (ε / 2) * (m T : ℝ) * T ≤ |(k : ℝ)|} +
          skellamMeasure (d T * r₁) (d T * r₂) {k : ℤ | (ε / 2) * T ≤ |(k : ℝ)|} := by
      obtain ⟨hm_eq, hm_pos, hm_le⟩ := hm_spec hT
      have hT_pos : 0 < T := by linarith
      have hlt1 : T - (m T : ℝ) < 1 := by rw [hm_eq]; linarith [Nat.lt_floor_add_one T]
      have hinc : {z : ℤ × ℤ | ε < dist (Y T z) (Z T z)} ⊆
          (Prod.fst ⁻¹' {k : ℤ | (ε / 2) * (m T : ℝ) * T ≤ |(k : ℝ)|}) ∪
          (Prod.snd ⁻¹' {k : ℤ | (ε / 2) * T ≤ |(k : ℝ)|}) := fun ⟨z₁, z₂⟩ hz_d ↦ by
        by_contra hnot
        simp only [mem_union, mem_preimage, Set.mem_ofPred_eq, not_or, not_le] at hnot
        rw [Set.mem_ofPred_eq, Real.dist_eq, show Y T (z₁, z₂) - Z T (z₁, z₂) =
          ((T - (m T : ℝ)) * (z₁ : ℝ)) / ((m T : ℝ) * T) - (z₂ : ℝ) / T by
            simp only [Y, Z, Int.cast_add]; field_simp [hm_pos.ne', hT_pos.ne']; ring] at hz_d
        have hb1 : |((T - (m T : ℝ)) * (z₁ : ℝ)) / ((m T : ℝ) * T)| < ε / 2 := by
          rw [abs_div, abs_mul, abs_of_nonneg (sub_nonneg.mpr hm_le),
            abs_of_pos (mul_pos hm_pos hT_pos), div_lt_iff₀ (mul_pos hm_pos hT_pos)]
          nlinarith [abs_nonneg (z₁ : ℝ), hnot.1]
        have hb2 : |(z₂ : ℝ) / T| < ε / 2 := by
          rw [abs_div, abs_of_pos hT_pos, div_lt_iff₀ hT_pos]; linarith [hnot.2]
        linarith [abs_sub (((T - (m T : ℝ)) * (z₁ : ℝ)) / ((m T : ℝ) * T)) ((z₂ : ℝ) / T)]
      refine (measure_mono hinc).trans ((measure_union_le _ _).trans ?_)
      rw [← Measure.map_apply measurable_fst .of_discrete,
        ← Measure.map_apply measurable_snd .of_discrete]
      simp [P, Measure.map_fst_prod, Measure.map_snd_prod]
    let B : ℝ := max (-M) 0 + 1
    let θ₂ : ℝ := (2 * B + 2) / ε
    have hθ₂ : 0 < θ₂ := div_pos (by positivity) hε
    let R : ℝ := (r₁ : ℝ) + r₂
    have h1 : limsup (fun T : ℝ ↦ ((invSpeedReal T : ℝ) : EReal) * ENNReal.log
        (skellamMeasure ((m T : ℝ≥0) * r₁) ((m T : ℝ≥0) * r₂)
          {k : ℤ | (ε / 2) * (m T : ℝ) * T ≤ |(k : ℝ)|})) atTop ≤ (-B : ℝ) := by
      refine limsup_mul_ennrealLog_le_of_eventually_le_exp eventually_invSpeedReal_pos ?_
      filter_upwards [eventually_ge_atTop
        (max 2 ((4 / ε) * (R * Real.exp 1 + B + Real.log 2)))] with T hT
      have hT2 : 2 ≤ T := le_trans (le_max_left _ _) hT
      obtain ⟨hm_eq, _, hm_le⟩ := hm_spec (by linarith)
      have hm_ge : T / 2 ≤ (m T : ℝ) := by rw [hm_eq]; linarith [Nat.lt_floor_add_one T]
      have hq : R * Real.exp 1 + B + Real.log 2 ≤ (ε / 4) * T := by
        have := mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) hT)
          (show 0 ≤ ε / 4 by positivity)
        field_simp [hε.ne'] at this ⊢; linarith
      refine (skellamMeasure_abs_ge_le _ _ zero_lt_one).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      rw [coe_invSpeedReal_of_nonneg (by linarith), div_inv_eq_mul]
      have hs_le : (((m T : ℝ≥0) * r₁ : ℝ≥0) : ℝ) + ((m T : ℝ≥0) * r₂ : ℝ≥0) ≤ T * R := by
        push_cast; simp only [R]; nlinarith [NNReal.coe_nonneg r₁, NNReal.coe_nonneg r₂]
      have hlog2 : Real.log 2 ≤ Real.log 2 * T :=
        le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) (by linarith)
      have hA_ge : (ε / 4) * T * T ≤ 1 * ((ε / 2) * (m T : ℝ) * T) := by
        have := mul_le_mul_of_nonneg_left hm_ge (show 0 ≤ (ε / 2) * T by positivity)
        linarith
      have hqT : (R * Real.exp 1 + B + Real.log 2) * T ≤ (ε / 4) * T * T := by nlinarith
      nlinarith [Real.exp_pos 1]
    have h2 : limsup (fun T : ℝ ↦ ((invSpeedReal T : ℝ) : EReal) * ENNReal.log
        (skellamMeasure (d T * r₁) (d T * r₂)
          {k : ℤ | (ε / 2) * T ≤ |(k : ℝ)|})) atTop ≤ (-B : ℝ) := by
      refine limsup_mul_ennrealLog_le_of_eventually_le_exp eventually_invSpeedReal_pos ?_
      filter_upwards [eventually_ge_atTop (max 1 (R * Real.exp θ₂ + Real.log 2))] with T hT
      obtain ⟨hm_eq, _, hm_le⟩ := hm_spec (le_trans (le_max_left _ _) hT)
      have hd_le : (d T : ℝ) ≤ 1 := by
        have hcoe : (d T : ℝ) = T - (m T : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr hm_le)
        rw [hcoe, hm_eq]; linarith [Nat.lt_floor_add_one T]
      have hs_le : ((d T * r₁ : ℝ≥0) : ℝ) + ((d T * r₂ : ℝ≥0) : ℝ) ≤ R := by
        push_cast; simp only [R]; nlinarith [NNReal.coe_nonneg r₁, NNReal.coe_nonneg r₂]
      have hθA : θ₂ * ((ε / 2) * T) = (B + 1) * T := by simp only [θ₂]; field_simp [hε.ne']
      refine (skellamMeasure_abs_ge_le _ _ hθ₂).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      rw [coe_invSpeedReal_of_nonneg (by linarith), div_inv_eq_mul]
      nlinarith [le_trans (le_max_right _ _) hT, Real.exp_pos θ₂]
    have hle_ev : ∀ᶠ T : ℝ in atTop,
        ((invSpeedReal T : ℝ) : EReal) * ENNReal.log (P T {z | ε < dist (Y T z) (Z T z)}) ≤
          ((invSpeedReal T : ℝ) : EReal) * ENNReal.log
            (skellamMeasure ((m T : ℝ≥0) * r₁) ((m T : ℝ≥0) * r₂)
                {k : ℤ | (ε / 2) * (m T : ℝ) * T ≤ |(k : ℝ)|} +
              skellamMeasure (d T * r₁) (d T * r₂) {k : ℤ | (ε / 2) * T ≤ |(k : ℝ)|}) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hsub T hT))
        (EReal.coe_nonneg.2 (invSpeedReal T).2)
    refine ((limsup_le_limsup hle_ev).trans ?_).trans
      (EReal.coe_le_coe_iff.mpr (show -B ≤ M by simp only [B]; linarith [le_max_left (-M) 0]))
    rw [limsup_mul_log_add tendsto_invSpeedReal_zero]; exact max_le h1 h2
  refine hasLDP_congr_eventually ?_ (HasLDP.of_areExponentiallyEquivalent
    tendsto_invSpeedReal_zero (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop) heq
    (isGoodRateFunction_skellamRate r₁.2 r₂.2) hY_ldp)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  obtain ⟨_, _, hm_le⟩ := hm_spec hT
  change ((P T).map ((fun k : ℤ ↦ (k : ℝ) / T) ∘ (fun z : ℤ × ℤ ↦ z.1 + z.2))) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  change skellamMeasure ((m T : ℝ≥0) * r₁) ((m T : ℝ≥0) * r₂) ∗
      skellamMeasure (d T * r₁) (d T * r₂) = _
  rw [skellamMeasure_conv_skellamMeasure]
  have hpar (r : ℝ≥0) : (m T : ℝ≥0) * r + d T * r = Real.toNNReal (T * r) := by
    ext
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast,
      Real.coe_toNNReal _ (sub_nonneg.mpr hm_le),
      Real.coe_toNNReal (T * r) (mul_nonneg (by linarith) r.2)]
    ring
  rw [hpar r₁, hpar r₂]

/-- **Continuous-speed Poisson LDP** as `T → +∞` with speed `invSpeedReal`. -/
theorem hasLDP_poissonMeasure_invSpeedReal (r : ℝ≥0) :
    HasLDP atTop invSpeedReal
      (fun T : ℝ ↦ (poissonMeasure (Real.toNNReal (T * r))).map (fun k : ℕ ↦ (k : ℝ) / T))
      (fun x ↦ poissonRate x (r : ℝ)) := by
  have h := hasLDP_skellamMeasure_invSpeedReal r 0
  rw [show skellamRate (r : ℝ) ((0 : ℝ≥0) : ℝ) = fun x ↦ poissonRate x (r : ℝ) by
    funext x; simp] at h
  refine hasLDP_congr_eventually (Eventually.of_forall fun T ↦ ?_) h
  dsimp only
  rw [NNReal.coe_zero, mul_zero, Real.toNNReal_zero, skellamMeasure_zero_right,
    Measure.map_map (by fun_prop) .of_discrete]
  rfl

/-- **Continuous-speed exponential-renewal count LDP** as `u → +∞` with speed `invSpeedReal`. -/
theorem hasLDP_renewalCountNat_invSpeedReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {r : ℝ≥0} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) :
    HasLDP atTop invSpeedReal
      (fun u : ℝ ↦ P.map (fun ω ↦ (renewalCountNat T (Real.toNNReal u) ω : ℝ) / u))
      (fun x ↦ poissonRate x (r : ℝ)) := by
  refine hasLDP_congr_eventually ?_ (hasLDP_poissonMeasure_invSpeedReal r)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  have hlaw_u := (hasLaw_renewalCountNat_poissonMeasure hindep hlaw (Real.toNNReal u)).map_eq
  have hr_eq : Real.toNNReal (u * r) = r * Real.toNNReal u := by
    ext
    rw [NNReal.coe_mul, Real.coe_toNNReal u hu,
      Real.coe_toNNReal (u * r) (mul_nonneg hu r.2), mul_comm]
  rw [hr_eq, ← hlaw_u, Measure.map_map (by fun_prop) (measurable_renewalCountNat hT _)]
  rfl

end ProbabilityTheory
