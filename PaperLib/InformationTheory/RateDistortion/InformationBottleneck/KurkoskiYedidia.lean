module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.RateDistortion.InformationBottleneck.SideInformation
public import PaperLib.InformationTheory.RateDistortion.InformationBottleneck.ThresholdQuantizer
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kurkoski–Yedidia Optimal Binary-Input Threshold Quantization

Posterior probabilities, binary log-likelihood ratios, variational Kullback–Leibler divergence
identities, and the Kurkoski–Yedidia contiguous-interval optimality theorem for deterministic
quantizers of binary-input discrete channels, together with a strict suboptimality example for
non-threshold quantizers.

## Main declarations

- `PaperLib.InformationTheory.condTrueProb`, `PaperLib.InformationTheory.condTrueProb_def`,
  `PaperLib.InformationTheory.condTrueProb_pure`,
  `PaperLib.InformationTheory.condTrueProb_nonneg`,
  `PaperLib.InformationTheory.condTrueProb_le_one`,
  `PaperLib.InformationTheory.condTrueProb_pos_of_pos`,
  `PaperLib.InformationTheory.condTrueProb_lt_one_of_pos`,
  `PaperLib.InformationTheory.condFalseProb`, `PaperLib.InformationTheory.condFalseProb_def`,
  `PaperLib.InformationTheory.condFalseProb_pure`,
  `PaperLib.InformationTheory.condFalseProb_nonneg`,
  `PaperLib.InformationTheory.condFalseProb_le_one`,
  `PaperLib.InformationTheory.condFalseProb_add_condTrueProb`,
  `PaperLib.InformationTheory.condFalseProb_eq_one_sub_condTrueProb`: conditional posterior
  probabilities.
- `PaperLib.InformationTheory.binaryPosteriorLLR`,
  `PaperLib.InformationTheory.binaryPosteriorLLR_def`,
  `PaperLib.InformationTheory.binaryPosteriorLLR_uniformFintype`,
  `PaperLib.InformationTheory.binaryPosteriorLLR_eq_log_one_sub_div`,
  `PaperLib.InformationTheory.binaryPosteriorLLR_le_iff_condTrueProb_le`,
  `PaperLib.InformationTheory.condTrueProb_antitone_of_binaryPosteriorLLR_mono`,
  `PaperLib.InformationTheory.condTrueProb_monotone_of_binaryPosteriorLLR_antitone`: binary
  posterior log-likelihood ratio.
- `PaperLib.InformationTheory.exists_thresholdQuantizer_mutualInfo_ge`,
  `PaperLib.InformationTheory.exists_thresholdQuantizer_mutualInfo_ge_base2`,
  `PaperLib.InformationTheory.exists_thresholdQuantizer_mutualInfo_ge_of_antitone`,
  `PaperLib.InformationTheory.exists_thresholdQuantizer_mutualInfo_ge_of_antitone_base2`,
  `PaperLib.InformationTheory.exists_thresholdQuantizer_mutualInfo_ge_of_llr_mono`,
  `PaperLib.InformationTheory.exists_thresholdQuantizer_mutualInfo_ge_of_llr_mono_base2`:
  Kurkoski–Yedidia optimality theorems in natural units and base-2 bits.
- `PaperLib.InformationTheory.exists_nonThreshold_suboptimal`: strict mutual-information
  improvement of an ordered threshold quantizer over an interleaved non-threshold quantizer on
  `Bool × Fin 4`.
-/

public section

noncomputable section

open scoped ENNReal unitInterval
open MeasureTheory InformationTheory

namespace PaperLib.InformationTheory

/-! ### Binary Posterior Probabilities and Log-Likelihood Ratios -/

section PosteriorAndLLR

variable {Y : Type*}

private lemma map_snd_toReal_bool (P : PMF (Bool × Y)) (y : Y) :
    (P.map Prod.snd y).toReal = (P (true, y)).toReal + (P (false, y)).toReal := by
  rw [PMF.map_snd_apply_fintype, Fintype.sum_bool,
    ENNReal.toReal_add (P.apply_ne_top _) (P.apply_ne_top _)]

private lemma apply_toReal_le_map_snd (P : PMF (Bool × Y)) (b : Bool) (y : Y) :
    (P (b, y)).toReal ≤ (P.map Prod.snd y).toReal := by
  rw [map_snd_toReal_bool]
  cases b <;> linarith [ENNReal.toReal_nonneg (a := P (true, y)),
    ENNReal.toReal_nonneg (a := P (false, y))]

private lemma apply_toReal_eq_zero_of_map_snd {P : PMF (Bool × Y)} {y : Y}
    (hy : (P.map Prod.snd y).toReal = 0) (b : Bool) : (P (b, y)).toReal = 0 :=
  le_antisymm ((apply_toReal_le_map_snd P b y).trans_eq hy) ENNReal.toReal_nonneg

private lemma div_map_snd_le_one (P : PMF (Bool × Y)) (b : Bool) (y : Y) :
    (P (b, y)).toReal / (P.map Prod.snd y).toReal ≤ 1 := by
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := P.map Prod.snd y)) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (apply_toReal_le_map_snd P b y)

/-- Posterior probability `P(X = true | Y = y)` of a binary joint PMF `P : PMF (Bool × Y)` at
output `y : Y` (defaulting to `0` when the marginal `P.map Prod.snd y` vanishes). -/
def condTrueProb (P : PMF (Bool × Y)) (y : Y) : ℝ :=
  (P (true, y)).toReal / (P.map Prod.snd y).toReal

/-- Definitional unfolding of `condTrueProb`. -/
theorem condTrueProb_def (P : PMF (Bool × Y)) (y : Y) :
    condTrueProb P y = (P (true, y)).toReal / (P.map Prod.snd y).toReal := by rfl

/-- Point-mass evaluation of `condTrueProb`. -/
@[simp]
theorem condTrueProb_pure (b : Bool) (y₀ : Y) :
    condTrueProb (PMF.pure (b, y₀)) y₀ = if b then 1 else 0 := by
  rw [condTrueProb_def, PMF.pure_map]; cases b <;> simp

/-- Posterior probability `condTrueProb P y` is nonnegative. -/
theorem condTrueProb_nonneg (P : PMF (Bool × Y)) (y : Y) : 0 ≤ condTrueProb P y :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Posterior probability `condTrueProb P y` is at most `1`. -/
theorem condTrueProb_le_one (P : PMF (Bool × Y)) (y : Y) : condTrueProb P y ≤ 1 :=
  div_map_snd_le_one P true y

/-- `condTrueProb P y` is strictly positive when `0 < (P (true, y)).toReal`. -/
theorem condTrueProb_pos_of_pos (P : PMF (Bool × Y)) {y : Y}
    (h : 0 < (P (true, y)).toReal) : 0 < condTrueProb P y := by
  rw [condTrueProb_def, map_snd_toReal_bool]
  exact div_pos h (add_pos_of_pos_of_nonneg h ENNReal.toReal_nonneg)

/-- `condTrueProb P y` is strictly less than `1` when `0 < (P (false, y)).toReal`. -/
theorem condTrueProb_lt_one_of_pos (P : PMF (Bool × Y)) {y : Y}
    (h : 0 < (P (false, y)).toReal) : condTrueProb P y < 1 := by
  rw [condTrueProb_def, map_snd_toReal_bool,
    div_lt_one (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg h)]; linarith

/-- Posterior probability `P(X = false | Y = y)` of a binary joint PMF `P : PMF (Bool × Y)` at
output `y : Y` (defaulting to `0` when the marginal `P.map Prod.snd y` vanishes). -/
def condFalseProb (P : PMF (Bool × Y)) (y : Y) : ℝ :=
  (P (false, y)).toReal / (P.map Prod.snd y).toReal

/-- Definitional unfolding of `condFalseProb`. -/
theorem condFalseProb_def (P : PMF (Bool × Y)) (y : Y) :
    condFalseProb P y = (P (false, y)).toReal / (P.map Prod.snd y).toReal := by rfl

/-- Point-mass evaluation of `condFalseProb`. -/
@[simp]
theorem condFalseProb_pure (b : Bool) (y₀ : Y) :
    condFalseProb (PMF.pure (b, y₀)) y₀ = if b then 0 else 1 := by
  rw [condFalseProb_def, PMF.pure_map]; cases b <;> simp

/-- Posterior probability `condFalseProb P y` is nonnegative. -/
theorem condFalseProb_nonneg (P : PMF (Bool × Y)) (y : Y) : 0 ≤ condFalseProb P y :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Posterior probability `condFalseProb P y` is at most `1`. -/
theorem condFalseProb_le_one (P : PMF (Bool × Y)) (y : Y) : condFalseProb P y ≤ 1 :=
  div_map_snd_le_one P false y

/-- On outputs with `P.map Prod.snd y ≠ 0`, binary posterior probabilities sum to `1`. -/
theorem condFalseProb_add_condTrueProb (P : PMF (Bool × Y)) {y : Y}
    (hy : P.map Prod.snd y ≠ 0) : condFalseProb P y + condTrueProb P y = 1 := by
  have hpos := (ENNReal.toReal_pos hy ((P.map Prod.snd).apply_ne_top y)).ne'
  rw [condFalseProb_def, condTrueProb_def, ← add_div, add_comm, ← map_snd_toReal_bool,
    div_self hpos]

/-- On outputs with `P.map Prod.snd y ≠ 0`, `condFalseProb P y = 1 - condTrueProb P y`. -/
theorem condFalseProb_eq_one_sub_condTrueProb (P : PMF (Bool × Y)) {y : Y}
    (hy : P.map Prod.snd y ≠ 0) : condFalseProb P y = 1 - condTrueProb P y :=
  eq_sub_of_add_eq (condFalseProb_add_condTrueProb P hy)

/-- Binary posterior log-likelihood ratio
$\ln(P(X = \mathrm{false} \mid Y = y) / P(X = \mathrm{true} \mid Y = y)) =
\ln(P(\mathrm{false}, y) / P(\mathrm{true}, y))$ for a binary joint PMF `P : PMF (Bool × Y)`. -/
def binaryPosteriorLLR (P : PMF (Bool × Y)) (y : Y) : ℝ :=
  Real.log ((P (false, y)).toReal / (P (true, y)).toReal)

/-- Definitional unfolding of `binaryPosteriorLLR`. -/
theorem binaryPosteriorLLR_def (P : PMF (Bool × Y)) (y : Y) :
    binaryPosteriorLLR P y = Real.log ((P (false, y)).toReal / (P (true, y)).toReal) := by rfl

/-- Under the uniform distribution on `Bool × Y`, `binaryPosteriorLLR` vanishes everywhere. -/
@[simp]
theorem binaryPosteriorLLR_uniformFintype [Fintype Y] [Nonempty Y] (y : Y) :
    binaryPosteriorLLR (PMF.uniformFintype (Bool × Y)) y = 0 := by
  rw [binaryPosteriorLLR_def, PMF.uniformFintype_apply, PMF.uniformFintype_apply]
  have hpos : 0 < ((Fintype.card (Bool × Y) : ℝ≥0∞)⁻¹).toReal := ENNReal.toReal_pos
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  rw [div_self hpos.ne', Real.log_one]

/-- Express `binaryPosteriorLLR P y` in terms of `condTrueProb P y` whenever both joint masses at
`y` are strictly positive. -/
theorem binaryPosteriorLLR_eq_log_one_sub_div (P : PMF (Bool × Y)) {y : Y}
    (h1 : 0 < (P (true, y)).toReal) (_h0 : 0 < (P (false, y)).toReal) :
    binaryPosteriorLLR P y = Real.log ((1 - condTrueProb P y) / condTrueProb P y) := by
  have hy : P.map Prod.snd y ≠ 0 := fun hz ↦ h1.ne' <| by
    rw [PMF.map_snd_apply_fintype, Fintype.sum_bool, add_eq_zero] at hz; simp [hz.1]
  have hy_pos := (ENNReal.toReal_pos hy ((P.map Prod.snd).apply_ne_top y)).ne'
  rw [binaryPosteriorLLR_def, ← condFalseProb_eq_one_sub_condTrueProb P hy, condFalseProb_def,
    condTrueProb_def, div_div_div_cancel_right₀ hy_pos]

/-- For full-support outputs `y₁, y₂`, `binaryPosteriorLLR P` reverses `condTrueProb P`. -/
theorem binaryPosteriorLLR_le_iff_condTrueProb_le (P : PMF (Bool × Y)) {y₁ y₂ : Y}
    (ht1 : 0 < (P (true, y₁)).toReal) (hf1 : 0 < (P (false, y₁)).toReal)
    (ht2 : 0 < (P (true, y₂)).toReal) (hf2 : 0 < (P (false, y₂)).toReal) :
    binaryPosteriorLLR P y₁ ≤ binaryPosteriorLLR P y₂ ↔
      condTrueProb P y₂ ≤ condTrueProb P y₁ := by
  rw [binaryPosteriorLLR_def, binaryPosteriorLLR_def,
    Real.log_le_log_iff (div_pos hf1 ht1) (div_pos hf2 ht2), div_le_div_iff₀ ht1 ht2,
    condTrueProb_def, condTrueProb_def, map_snd_toReal_bool, map_snd_toReal_bool,
    div_le_div_iff₀ (add_pos ht2 hf2) (add_pos ht1 hf1)]
  constructor <;> intro h <;> linarith

/-- When both input labels have strictly positive joint mass at every output `y`, a monotone
non-decreasing `binaryPosteriorLLR P` implies `condTrueProb P` is antitone. -/
theorem condTrueProb_antitone_of_binaryPosteriorLLR_mono [Preorder Y] (P : PMF (Bool × Y))
    (hpos : ∀ y : Y, 0 < (P (true, y)).toReal ∧ 0 < (P (false, y)).toReal)
    (hmono : Monotone (binaryPosteriorLLR P)) : Antitone (condTrueProb P) := fun y₁ y₂ hy ↦
  (binaryPosteriorLLR_le_iff_condTrueProb_le P
    (hpos y₁).1 (hpos y₁).2 (hpos y₂).1 (hpos y₂).2).mp (hmono hy)

/-- When both input labels have strictly positive joint mass at every output `y`, an antitone
`binaryPosteriorLLR P` implies `condTrueProb P` is monotone non-decreasing. -/
theorem condTrueProb_monotone_of_binaryPosteriorLLR_antitone [Preorder Y] (P : PMF (Bool × Y))
    (hpos : ∀ y : Y, 0 < (P (true, y)).toReal ∧ 0 < (P (false, y)).toReal)
    (hanti : Antitone (binaryPosteriorLLR P)) : Monotone (condTrueProb P) := fun y₁ y₂ hy ↦
  (binaryPosteriorLLR_le_iff_condTrueProb_le P
    (hpos y₂).1 (hpos y₂).2 (hpos y₁).1 (hpos y₁).2).mp (hanti hy)

end PosteriorAndLLR

/-! ### Kurkoski–Yedidia Variational Proof and Optimality Theorems -/

section KurkoskiYedidia

private def condTrueProbUnit {N : ℕ} (P : PMF (Bool × Fin N)) (y : Fin N) : unitInterval :=
  ⟨condTrueProb P y, condTrueProb_nonneg P y, condTrueProb_le_one P y⟩

private def priorTrueUnit {N : ℕ} (P : PMF (Bool × Fin N)) : unitInterval :=
  ⟨(P.map Prod.fst true).toReal, ENNReal.toReal_nonneg, by
    have hsum : (P.map Prod.fst true).toReal + (P.map Prod.fst false).toReal = 1 := by
      simpa [Fintype.sum_bool] using PMF.sum_toReal_eq_one (P.map Prod.fst)
    linarith [ENNReal.toReal_nonneg (a := P.map Prod.fst false)]⟩

private def fiberMass {N M : ℕ} (P : PMF (Bool × Fin N)) (Q : Fin N → Fin M)
    (t : Fin M) : ℝ :=
  ∑ y : Fin N, if Q y = t then (P.map Prod.snd y).toReal else 0

private def fiberBoolMass {N M : ℕ} (P : PMF (Bool × Fin N)) (Q : Fin N → Fin M) (b : Bool)
    (t : Fin M) : ℝ :=
  ∑ y : Fin N, if Q y = t then (P (b, y)).toReal else 0

private lemma fiberMass_nonneg {N M : ℕ} (P : PMF (Bool × Fin N)) (Q : Fin N → Fin M)
    (t : Fin M) : 0 ≤ fiberMass P Q t :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

private lemma fiberBoolMass_nonneg {N M : ℕ} (P : PMF (Bool × Fin N)) (Q : Fin N → Fin M)
    (b : Bool) (t : Fin M) : 0 ≤ fiberBoolMass P Q b t :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

private lemma fiberMass_eq_add {N M : ℕ} (P : PMF (Bool × Fin N)) (Q : Fin N → Fin M)
    (t : Fin M) : fiberMass P Q t = fiberBoolMass P Q true t + fiberBoolMass P Q false t := by
  simp only [fiberMass, fiberBoolMass, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> [exact map_snd_toReal_bool P y; simp]

private lemma fiberBoolMass_le_fiberMass {N M : ℕ} (P : PMF (Bool × Fin N)) (Q : Fin N → Fin M)
    (b : Bool) (t : Fin M) : fiberBoolMass P Q b t ≤ fiberMass P Q t := by
  rw [fiberMass_eq_add]
  cases b <;> linarith [fiberBoolMass_nonneg P Q true t, fiberBoolMass_nonneg P Q false t]

private lemma single_le_fiber_sum {N M : ℕ} (Q : Fin N → Fin M) (f : Fin N → ℝ)
    (hf : ∀ y, 0 ≤ f y) (y : Fin N) :
    f y ≤ ∑ y' : Fin N, if Q y' = Q y then f y' else 0 :=
  (ite_eq_left_iff.mpr fun h ↦ absurd rfl h).symm.trans_le (Finset.single_le_sum
    (f := fun y' ↦ if Q y' = Q y then f y' else 0)
    (fun y' _ ↦ by split_ifs <;> [exact hf y'; exact le_rfl]) (Finset.mem_univ y))

private def clusterTrueProb {N M : ℕ} (P : PMF (Bool × Fin N)) (Q : Fin N → Fin M)
    (t : Fin M) : unitInterval :=
  ⟨fiberBoolMass P Q true t / fiberMass P Q t,
    div_nonneg (fiberBoolMass_nonneg P Q true t) (fiberMass_nonneg P Q t), by
      rcases eq_or_lt_of_le (fiberMass_nonneg P Q t) with h0 | hpos
      · rw [← h0, div_zero]; exact zero_le_one
      · exact (div_le_one hpos).mpr (fiberBoolMass_le_fiberMass P Q true t)⟩

private lemma binaryKL_ne_top_of_boundary {p q : unitInterval}
    (h0 : (q : ℝ) = 0 → p = 0) (h1 : (q : ℝ) = 1 → p = 1) : binaryKL p q ≠ ∞ := by
  rcases eq_or_lt_of_le q.2.1 with hq0 | hq0
  · rw [show q = 0 from Subtype.ext hq0.symm, h0 hq0.symm, binaryKL_self]
    exact ENNReal.zero_ne_top
  · rcases eq_or_lt_of_le q.2.2 with hq1 | hq1
    · rw [show q = 1 from Subtype.ext hq1, h1 hq1, binaryKL_self]; exact ENNReal.zero_ne_top
    · exact binaryKL_ne_top_of_pos_of_lt_one _ hq0 hq1

private lemma binaryKL_clusterTrueProb_ne_top {N M : ℕ} (P : PMF (Bool × Fin N))
    (Q : Fin N → Fin M) (y : Fin N) (hy : (P.map Prod.snd y).toReal ≠ 0) :
    binaryKL (condTrueProbUnit P y) (clusterTrueProb P Q (Q y)) ≠ ∞ := by
  set t := Q y
  have hm_pos : 0 < fiberMass P Q t :=
    (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hy)).trans_le (single_le_fiber_sum Q
      (fun y' ↦ (P.map Prod.snd y').toReal) (fun _ ↦ ENNReal.toReal_nonneg) y)
  refine binaryKL_ne_top_of_boundary (fun h0 ↦ ?_) (fun h1 ↦ ?_)
  · have hp1_0 : (P (true, y)).toReal = 0 := le_antisymm
      ((single_le_fiber_sum Q (fun y' ↦ (P (true, y')).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
        y).trans_eq ((div_eq_zero_iff.mp h0).resolve_right hm_pos.ne')) ENNReal.toReal_nonneg
    exact Subtype.ext (by simp [condTrueProbUnit, condTrueProb, hp1_0])
  · have hm1_eq : fiberBoolMass P Q true t = fiberMass P Q t :=
      (div_eq_one_iff_eq hm_pos.ne').mp h1
    have hm0_0 : fiberBoolMass P Q false t = 0 := by linarith [fiberMass_eq_add P Q t]
    have hp0_0 : (P (false, y)).toReal = 0 := le_antisymm ((single_le_fiber_sum Q
      (fun y' ↦ (P (false, y')).toReal) (fun _ ↦ ENNReal.toReal_nonneg) y).trans_eq hm0_0)
      ENNReal.toReal_nonneg
    refine Subtype.ext (by
      change (P (true, y)).toReal / (P.map Prod.snd y).toReal = 1
      have hp1_ne : (P (true, y)).toReal ≠ 0 := fun hp1_0 ↦
        hy (by rw [map_snd_toReal_bool, hp1_0, hp0_0, add_zero])
      rw [map_snd_toReal_bool, hp0_0, add_zero, div_self hp1_ne])

private lemma toReal_binaryKL_of_pos_of_lt_one (p : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    (binaryKL p q).toReal = (p : ℝ) * Real.log ((p : ℝ) / q) +
      (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q)) := by
  rw [binaryKL_of_pos_of_lt_one p hq0 hq1]
  refine ENNReal.toReal_ofReal (by_contra fun hlt ↦ ?_); push Not at hlt
  have hle := (ofReal_two_mul_sq_sub_le_binaryKL p q).trans_eq
    ((binaryKL_of_pos_of_lt_one p hq0 hq1).trans (ENNReal.ofReal_of_nonpos hlt.le))
  have h0' : ENNReal.ofReal (2 * ((p : ℝ) - q) ^ 2) = 0 := le_antisymm hle (by simp)
  rw [ENNReal.ofReal_eq_zero] at h0'
  have hpq : p = q := Subtype.ext
    (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))
  subst hpq; simp [hq0.ne', (sub_pos.mpr hq1).ne'] at hlt

private lemma toReal_binaryKL_eq_negMulLog_sub {p q : unitInterval} (h : binaryKL p q ≠ ∞) :
    (binaryKL p q).toReal = -Real.negMulLog (p : ℝ) - Real.negMulLog (1 - (p : ℝ)) -
      ((p : ℝ) * Real.log (q : ℝ) + (1 - (p : ℝ)) * Real.log (1 - (q : ℝ))) := by
  rcases eq_or_lt_of_le q.2.1 with hq0 | hq0
  · obtain rfl : q = 0 := Subtype.ext hq0.symm
    obtain rfl : p = 0 := by_contra fun hne ↦
      h ((binaryKL_zero_right p).trans (ite_eq_right_iff.mpr fun h' ↦ absurd h' hne))
    simp
  · rcases eq_or_lt_of_le q.2.2 with hq1 | hq1
    · obtain rfl : q = 1 := Subtype.ext hq1
      obtain rfl : p = 1 := by_contra fun hne ↦
        h ((binaryKL_one_right p).trans (ite_eq_right_iff.mpr fun h' ↦ absurd h' hne))
      simp
    · rw [toReal_binaryKL_of_pos_of_lt_one p hq0 hq1]
      have hp_term : (p : ℝ) * Real.log ((p : ℝ) / q) =
          -Real.negMulLog (p : ℝ) - (p : ℝ) * Real.log (q : ℝ) := by
        rcases eq_or_lt_of_le p.2.1 with hp0 | hp0
        · simp [← hp0]
        · rw [Real.log_div hp0.ne' hq0.ne', Real.negMulLog]; ring
      have h1p_term : (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q)) =
          -Real.negMulLog (1 - (p : ℝ)) - (1 - (p : ℝ)) * Real.log (1 - (q : ℝ)) := by
        rcases eq_or_lt_of_le p.2.2 with hp1 | hp1
        · simp [hp1]
        · rw [Real.log_div (sub_pos.mpr hp1).ne' (sub_pos.mpr hq1).ne', Real.negMulLog]; ring
      linarith

private lemma toReal_binaryKL_sub_toReal_binaryKL {p q₁ q₂ : unitInterval}
    (h1 : binaryKL p q₁ ≠ ∞) (h2 : binaryKL p q₂ ≠ ∞) :
    (binaryKL p q₁).toReal - (binaryKL p q₂).toReal =
      (p : ℝ) * (Real.log (q₂ : ℝ) - Real.log (q₁ : ℝ)) +
        (1 - (p : ℝ)) * (Real.log (1 - (q₂ : ℝ)) - Real.log (1 - (q₁ : ℝ))) := by
  rw [toReal_binaryKL_eq_negMulLog_sub h1, toReal_binaryKL_eq_negMulLog_sub h2]; ring

private lemma binaryKL_single_crossing {η₁ η₂ a b : unitInterval}
    (hη : η₁ ≤ η₂) (hab : a < b)
    (h1 : binaryKL η₁ b < binaryKL η₁ a) (h2 : binaryKL η₂ a ≤ binaryKL η₂ b) : False := by
  have hab_real : (a : ℝ) < (b : ℝ) := hab
  have hnot_top1 : η₂ ≠ 1 → binaryKL η₁ 1 < binaryKL η₁ a → False := fun hη₂_ne1 hlt1 ↦ by
    have hη₁_ne1 : η₁ ≠ 1 := fun h1' ↦
      hη₂_ne1 (Subtype.ext (le_antisymm η₂.2.2 ((congrArg Subtype.val h1').symm.trans_le hη)))
    rw [(binaryKL_one_right η₁).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hη₁_ne1)] at hlt1
    exact not_top_lt hlt1
  rcases eq_or_lt_of_le a.2.1 with ha0 | ha0
  · obtain rfl : a = 0 := Subtype.ext ha0.symm
    have hη₁_ne : η₁ ≠ 0 := fun h0 ↦ by rw [h0, binaryKL_self] at h1; exact not_lt_zero h1
    have hη₂_ne : η₂ ≠ 0 := fun h0 ↦ hη₁_ne (Subtype.ext
      (le_antisymm (le_trans hη (congrArg Subtype.val h0).le) η₁.2.1))
    rw [(binaryKL_zero_right η₂).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hη₂_ne),
      top_le_iff] at h2
    obtain rfl : b = 1 := Subtype.ext (by_contra fun hlt ↦
      absurd h2 (binaryKL_ne_top_of_pos_of_lt_one η₂ hab_real (lt_of_le_of_ne b.2.2 hlt)))
    exact hnot_top1
      (fun h1' ↦ by rw [h1', binaryKL_self] at h2; exact absurd h2 ENNReal.zero_ne_top) h1
  · rcases eq_or_lt_of_le b.2.2 with hb1 | hb1
    · obtain rfl : b = 1 := Subtype.ext hb1
      exact hnot_top1 (fun h1' ↦ by
        rw [h1', binaryKL_self, nonpos_iff_eq_zero, binaryKL_eq_zero_iff] at h2
        exact hab.ne h2.symm) h1
    · have ha1 : (a : ℝ) < 1 := hab_real.trans hb1
      have hb0 : 0 < (b : ℝ) := ha0.trans hab_real
      have hfin : ∀ p : unitInterval, binaryKL p a ≠ ∞ ∧ binaryKL p b ≠ ∞ := fun p ↦
        ⟨binaryKL_ne_top_of_pos_of_lt_one p ha0 ha1, binaryKL_ne_top_of_pos_of_lt_one p hb0 hb1⟩
      have h1_real := ENNReal.toReal_strict_mono (hfin η₁).1 h1
      have h2_real := ENNReal.toReal_mono (hfin η₂).2 h2
      have hdiff1 := toReal_binaryKL_sub_toReal_binaryKL (hfin η₁).2 (hfin η₁).1
      have hdiff2 := toReal_binaryKL_sub_toReal_binaryKL (hfin η₂).2 (hfin η₂).1
      have hlog1 := sub_neg.mpr (Real.log_lt_log ha0 hab_real)
      have hlog2 := sub_pos.mpr (Real.log_lt_log (sub_pos.mpr hb1) (sub_lt_sub_left hab_real 1))
      have hprod := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (show (η₁ : ℝ) ≤ η₂ from hη))
        (by linarith : (Real.log (a : ℝ) - Real.log (b : ℝ)) -
          (Real.log (1 - (a : ℝ)) - Real.log (1 - (b : ℝ))) ≤ 0)
      linarith

private lemma map_quantizer_real_singleton {N M : ℕ} (P : PMF (Bool × Fin N))
    (Q : Fin N → Fin M) (b : Bool) (t : Fin M) :
    (P.toMeasure.map (fun ω : Bool × Fin N ↦ (ω.1, Q ω.2))).real {(b, t)} =
      fiberBoolMass P Q b t := by
  have hm : Measurable (fun ω : Bool × Fin N ↦ (ω.1, Q ω.2)) := Measurable.of_discrete
  rw [Measure.real, Measure.map_apply hm (measurableSet_singleton (b, t)),
    show (fun ω : Bool × Fin N ↦ (ω.1, Q ω.2)) ⁻¹' {(b, t)} =
      ((Finset.univ.filter fun ω : Bool × Fin N ↦ (ω.1, Q ω.2) = (b, t) :
        Finset (Bool × Fin N)) : Set (Bool × Fin N)) from by ext ω; simp,
    ← MeasureTheory.sum_measure_singleton (μ := P.toMeasure),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), Finset.sum_filter]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ by cases b <;> simp [Prod.ext_iff]

private lemma fst_real_singleton_bool {M : ℕ} (ρ : Measure (Bool × Fin M))
    [IsFiniteMeasure ρ] (b : Bool) : ρ.fst.real {b} = ∑ t : Fin M, ρ.real {(b, t)} := by
  rw [Measure.real, Measure.fst_apply (measurableSet_singleton b)]
  have hpre : Prod.fst ⁻¹' ({b} : Set Bool) =
      ((Finset.univ.image fun t : Fin M ↦ (b, t) : Finset (Bool × Fin M)) :
        Set (Bool × Fin M)) := by ext ⟨b', t'⟩; simp [eq_comm]
  rw [hpre, ← MeasureTheory.sum_measure_singleton (μ := ρ),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
    Finset.sum_image (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2)]; rfl

private lemma snd_real_singleton_fin {M : ℕ} (ρ : Measure (Bool × Fin M))
    [IsFiniteMeasure ρ] (t : Fin M) : ρ.snd.real {t} = ∑ b : Bool, ρ.real {(b, t)} := by
  rw [Measure.real, Measure.snd_apply (measurableSet_singleton t)]
  have hpre : Prod.snd ⁻¹' ({t} : Set (Fin M)) =
      ((Finset.univ.image fun b : Bool ↦ (b, t) : Finset (Bool × Fin M)) :
        Set (Bool × Fin M)) := by ext ⟨b', t'⟩; cases b' <;> simp [eq_comm]
  rw [hpre, ← MeasureTheory.sum_measure_singleton (μ := ρ),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
    Finset.sum_image (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1)]; rfl

private lemma sum_mul_fiber_eq {N M : ℕ} (Q : Fin N → Fin M) (f : Fin N → ℝ) (g : Fin M → ℝ) :
    (∑ y : Fin N, f y * g (Q y)) =
      ∑ t : Fin M, (∑ y : Fin N, if Q y = t then f y else 0) * g t := by
  simp_rw [fun y ↦ show f y * g (Q y) = ∑ t : Fin M, if Q y = t then f y * g t else 0 from by
    rw [Finset.sum_ite_eq Finset.univ (Q y)]; simp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp

private lemma mul_log_div_sub_log {a m π : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) :
    a * (Real.log (a / m) - Real.log π) =
      -a * Real.log π + -a * Real.log m - Real.negMulLog a := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · rw [Real.log_div ha_pos.ne' (lt_of_lt_of_le ha_pos ham).ne', Real.negMulLog]; ring

private lemma mutualInfoRV_quantizer_eq {N M : ℕ} (P : PMF (Bool × Fin N))
    (Q : Fin N → Fin M) :
    (∑ t : Fin M, (fiberBoolMass P Q true t *
        (Real.log (clusterTrueProb P Q t : ℝ) - Real.log (P.map Prod.fst true).toReal) +
      fiberBoolMass P Q false t * (Real.log (1 - (clusterTrueProb P Q t : ℝ)) -
        Real.log (P.map Prod.fst false).toReal))) =
      (mutualInfoRV Prod.fst (Q ∘ Prod.snd) P.toMeasure).toReal := by
  let ρ := P.toMeasure.map (fun ω : Bool × Fin N ↦ (ω.1, Q ω.2))
  rw [mutualInfoRV_def]; change (∑ t : Fin M, _) = (mutualInfo ρ).toReal
  rw [toReal_mutualInfo_eq ρ]
  have hρ_b : ∀ b t, ρ.real {(b, t)} = fiberBoolMass P Q b t := map_quantizer_real_singleton P Q
  have hfst_b : ∀ b : Bool, ρ.fst.real {b} = (P.map Prod.fst b).toReal := fun b ↦ by
    rw [fst_real_singleton_bool]; simp_rw [hρ_b b, fiberBoolMass]; rw [Finset.sum_comm]
    simp_rw [Finset.sum_ite_eq Finset.univ, Finset.mem_univ, ite_true]
    rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum (fun _ _ ↦ P.apply_ne_top _)]
  have hsnd_t : ∀ t : Fin M, ρ.snd.real {t} = fiberMass P Q t := fun t ↦ by
    rw [snd_real_singleton_fin, Fintype.sum_bool, hρ_b true t, hρ_b false t, fiberMass_eq_add]
  have hsum_m : ∀ b : Bool, (∑ t : Fin M, fiberBoolMass P Q b t) = (P.map Prod.fst b).toReal :=
    fun b ↦ by rw [← hfst_b b, fst_real_singleton_bool]; simp_rw [hρ_b]
  rw [shannonEntropyReal_def, Fintype.sum_bool, hfst_b true, hfst_b false, shannonEntropyReal_def]
  simp_rw [hsnd_t]; rw [shannonEntropyReal_def, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, hρ_b true, hρ_b false]
  have hneg : ∀ b : Bool, Real.negMulLog (P.map Prod.fst b).toReal =
      ∑ t : Fin M, -(fiberBoolMass P Q b t * Real.log (P.map Prod.fst b).toReal) := fun b ↦ by
    rw [Real.negMulLog]; nth_rw 1 [← hsum_m b]
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul]; simp_rw [← neg_mul]
  rw [hneg true, hneg false, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hm1_le := fiberBoolMass_le_fiberMass P Q true t
  have hm0_le := fiberBoolMass_le_fiberMass P Q false t
  have h1_part := mul_log_div_sub_log (fiberBoolMass_nonneg P Q true t) hm1_le
    (π := (P.map Prod.fst true).toReal)
  have h0_part : fiberBoolMass P Q false t * (Real.log (1 - (clusterTrueProb P Q t : ℝ)) -
      Real.log (P.map Prod.fst false).toReal) =
      -fiberBoolMass P Q false t * Real.log (P.map Prod.fst false).toReal +
        -fiberBoolMass P Q false t * Real.log (fiberMass P Q t) -
        Real.negMulLog (fiberBoolMass P Q false t) := by
    by_cases hm0 : fiberBoolMass P Q false t = 0
    · simp [hm0]
    · have hm_ne := (lt_of_lt_of_le
        (lt_of_le_of_ne (fiberBoolMass_nonneg P Q false t) (Ne.symm hm0)) hm0_le).ne'
      rw [show 1 - (clusterTrueProb P Q t : ℝ) = fiberBoolMass P Q false t / fiberMass P Q t from
        by change 1 - fiberBoolMass P Q true t / fiberMass P Q t = _
           rw [one_sub_div hm_ne]
           exact congrArg (· / fiberMass P Q t) (by linarith [fiberMass_eq_add P Q t])]
      exact mul_log_div_sub_log (fiberBoolMass_nonneg P Q false t) hm0_le
  have hneg_mQ : Real.negMulLog (fiberMass P Q t) =
      -fiberBoolMass P Q true t * Real.log (fiberMass P Q t) +
        -fiberBoolMass P Q false t * Real.log (fiberMass P Q t) := by
    rw [Real.negMulLog, fiberMass_eq_add]; ring
  change fiberBoolMass P Q true t * (Real.log (fiberBoolMass P Q true t / fiberMass P Q t) -
      Real.log (P.map Prod.fst true).toReal) + fiberBoolMass P Q false t *
      (Real.log (1 - (clusterTrueProb P Q t : ℝ)) - Real.log (P.map Prod.fst false).toReal) = _
  linarith

private lemma binaryKL_prior_ne_top {N : ℕ} (P : PMF (Bool × Fin N)) (y : Fin N)
    (hy : (P.map Prod.snd y).toReal ≠ 0) :
    binaryKL (condTrueProbUnit P y) (priorTrueUnit P) ≠ ∞ := by
  have hle_fst : ∀ b : Bool, (P (b, y)).toReal ≤ (P.map Prod.fst b).toReal := fun b ↦ by
    rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum (fun _ _ ↦ P.apply_ne_top _)]
    exact Finset.single_le_sum (f := fun y' : Fin N ↦ (P (b, y')).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ y)
  refine binaryKL_ne_top_of_boundary (fun h0 ↦ ?_) (fun h1 ↦ ?_)
  · have hp1_0 := le_antisymm ((hle_fst true).trans_eq h0) ENNReal.toReal_nonneg
    exact Subtype.ext (by simp [condTrueProbUnit, condTrueProb, hp1_0])
  · have hsum := PMF.sum_toReal_eq_one (P.map Prod.fst); rw [Fintype.sum_bool] at hsum
    have hp0_0 := le_antisymm ((hle_fst false).trans_eq
      (by change (P.map Prod.fst true).toReal = 1 at h1; linarith)) ENNReal.toReal_nonneg
    refine Subtype.ext (by
      change (P (true, y)).toReal / (P.map Prod.snd y).toReal = 1
      have hp1_ne : (P (true, y)).toReal ≠ 0 := fun hp1_0 ↦
        hy (by rw [map_snd_toReal_bool, hp1_0, hp0_0, add_zero])
      rw [map_snd_toReal_bool, hp0_0, add_zero, div_self hp1_ne])

private lemma binaryKL_cluster_target_ne_top {N M : ℕ} (P : PMF (Bool × Fin N))
    (Q : Fin N → Fin M) (r : Fin M → unitInterval)
    (hr : ∀ y : Fin N, (P.map Prod.snd y).toReal ≠ 0 →
      binaryKL (condTrueProbUnit P y) (r (Q y)) ≠ ∞)
    (t : Fin M) (ht : fiberMass P Q t ≠ 0) :
    binaryKL (clusterTrueProb P Q t) (r t) ≠ ∞ := by
  refine binaryKL_ne_top_of_boundary (fun hr0 ↦ ?_) (fun hr1 ↦ ?_)
  · have hm1_0 : fiberBoolMass P Q true t = 0 := Finset.sum_eq_zero fun y _ ↦ by
      split_ifs with hyQ
      · by_cases hy : (P.map Prod.snd y).toReal = 0
        · exact apply_toReal_eq_zero_of_map_snd hy true
        · have hfin := hr y hy; rw [hyQ, show r t = 0 from Subtype.ext hr0] at hfin
          have hη0 : condTrueProbUnit P y = 0 := by_contra fun hne ↦
            hfin ((binaryKL_zero_right _).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hne))
          exact (div_eq_zero_iff.mp (congrArg Subtype.val hη0)).resolve_right hy
      · rfl
    exact Subtype.ext (by change fiberBoolMass P Q true t / fiberMass P Q t = 0; simp [hm1_0])
  · have hm0_0 : fiberBoolMass P Q false t = 0 := Finset.sum_eq_zero fun y _ ↦ by
      split_ifs with hyQ
      · by_cases hy : (P.map Prod.snd y).toReal = 0
        · exact apply_toReal_eq_zero_of_map_snd hy false
        · have hfin := hr y hy; rw [hyQ, show r t = 1 from Subtype.ext hr1] at hfin
          have hη1 : condTrueProbUnit P y = 1 := by_contra fun hne ↦
            hfin ((binaryKL_one_right _).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hne))
          have hp1_eq := (div_eq_one_iff_eq hy).mp (congrArg Subtype.val hη1)
          linarith [map_snd_toReal_bool P y]
      · rfl
    exact Subtype.ext (by
      change fiberBoolMass P Q true t / fiberMass P Q t = 1
      rw [fiberMass_eq_add, hm0_0, add_zero,
        div_self (by rwa [fiberMass_eq_add, hm0_0, add_zero] at ht)])

private lemma variational_mutualInfo_identity {N M : ℕ} (P : PMF (Bool × Fin N))
    (Q : Fin N → Fin M) (r : Fin M → unitInterval)
    (hr : ∀ y : Fin N, (P.map Prod.snd y).toReal ≠ 0 →
      binaryKL (condTrueProbUnit P y) (r (Q y)) ≠ ∞) :
    ∑ y : Fin N, (P.map Prod.snd y).toReal *
        ((binaryKL (condTrueProbUnit P y) (priorTrueUnit P)).toReal -
          (binaryKL (condTrueProbUnit P y) (r (Q y))).toReal) =
      (mutualInfoRV Prod.fst (Q ∘ Prod.snd) P.toMeasure).toReal -
        ∑ t : Fin M, fiberMass P Q t * (binaryKL (clusterTrueProb P Q t) (r t)).toReal := by
  let pY : Fin N → ℝ := fun y ↦ (P.map Prod.snd y).toReal
  let p1 : Fin N → ℝ := fun y ↦ (P (true, y)).toReal
  let p0 : Fin N → ℝ := fun y ↦ (P (false, y)).toReal
  let π1 : ℝ := (P.map Prod.fst true).toReal
  let π0 : ℝ := (P.map Prod.fst false).toReal
  let qQ := clusterTrueProb P Q
  have hpY_mul_η : ∀ y : Fin N, pY y * (condTrueProbUnit P y : ℝ) = p1 y := fun y ↦ by
    by_cases hy : pY y = 0
    · simp [p1, hy, apply_toReal_eq_zero_of_map_snd hy true, condTrueProbUnit, condTrueProb]
    · exact mul_div_cancel₀ _ hy
  have hpY_mul_1subη : ∀ y : Fin N, pY y * (1 - (condTrueProbUnit P y : ℝ)) = p0 y := fun y ↦ by
    rw [mul_sub, mul_one, hpY_mul_η]; change (P.map Prod.snd y).toReal - p1 y = p0 y
    rw [map_snd_toReal_bool]; ring
  have hπ0_eq : 1 - (priorTrueUnit P : ℝ) = π0 := by
    have hsum := PMF.sum_toReal_eq_one (P.map Prod.fst)
    rw [Fintype.sum_bool] at hsum; change 1 - π1 = π0; linarith
  have hy_expand : ∀ y : Fin N,
      pY y * ((binaryKL (condTrueProbUnit P y) (priorTrueUnit P)).toReal -
        (binaryKL (condTrueProbUnit P y) (r (Q y))).toReal) =
      p1 y * (Real.log (r (Q y) : ℝ) - Real.log π1) +
        p0 y * (Real.log (1 - (r (Q y) : ℝ)) - Real.log π0) := fun y ↦ by
    by_cases hy : pY y = 0
    · simp [p1, p0, hy, apply_toReal_eq_zero_of_map_snd hy true,
        apply_toReal_eq_zero_of_map_snd hy false]
    · rw [toReal_binaryKL_sub_toReal_binaryKL (binaryKL_prior_ne_top P y hy) (hr y hy),
        mul_add, ← mul_assoc, ← mul_assoc, hpY_mul_η, hpY_mul_1subη, hπ0_eq]; rfl
  change (∑ y : Fin N, pY y * ((binaryKL (condTrueProbUnit P y) (priorTrueUnit P)).toReal -
      (binaryKL (condTrueProbUnit P y) (r (Q y))).toReal)) = _
  simp_rw [hy_expand, Finset.sum_add_distrib]
  have hmQ_mul_qQ : ∀ t, fiberMass P Q t * (qQ t : ℝ) = fiberBoolMass P Q true t := fun t ↦ by
    by_cases ht : fiberMass P Q t = 0
    · have h0 := le_antisymm (ht ▸ fiberBoolMass_le_fiberMass P Q true t)
        (fiberBoolMass_nonneg P Q true t)
      simp [qQ, clusterTrueProb, ht, h0]
    · exact mul_div_cancel₀ _ ht
  have hmQ_mul_1subqQ : ∀ t, fiberMass P Q t * (1 - (qQ t : ℝ)) = fiberBoolMass P Q false t :=
    fun t ↦ by rw [mul_sub, mul_one, hmQ_mul_qQ, fiberMass_eq_add]; ring
  have hKL_diff : (∑ t : Fin M, (fiberBoolMass P Q true t * (Real.log (qQ t : ℝ) - Real.log π1) +
      fiberBoolMass P Q false t * (Real.log (1 - (qQ t : ℝ)) - Real.log π0))) -
      (∑ t : Fin M, (fiberBoolMass P Q true t * (Real.log (r t : ℝ) - Real.log π1) +
      fiberBoolMass P Q false t * (Real.log (1 - (r t : ℝ)) - Real.log π0))) =
      ∑ t : Fin M, fiberMass P Q t * (binaryKL (qQ t) (r t)).toReal := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : fiberMass P Q t = 0
    · have hm1_0 := le_antisymm (ht ▸ fiberBoolMass_le_fiberMass P Q true t)
        (fiberBoolMass_nonneg P Q true t)
      have hm0_0 : fiberBoolMass P Q false t = 0 := by linarith [fiberMass_eq_add P Q t]
      simp [ht, hm1_0, hm0_0]
    · have hself : binaryKL (qQ t) (qQ t) ≠ ∞ := by rw [binaryKL_self]; exact ENNReal.zero_ne_top
      have hsub := toReal_binaryKL_sub_toReal_binaryKL hself
        (binaryKL_cluster_target_ne_top P Q r hr t ht)
      rw [binaryKL_self, ENNReal.toReal_zero, zero_sub] at hsub
      rw [← hmQ_mul_qQ t, ← hmQ_mul_1subqQ t, neg_eq_iff_eq_neg.mp hsub]; ring
  rw [sum_mul_fiber_eq Q p1 (fun t ↦ Real.log (r t : ℝ) - Real.log π1),
    sum_mul_fiber_eq Q p0 (fun t ↦ Real.log (1 - (r t : ℝ)) - Real.log π0),
    ← Finset.sum_add_distrib]
  change (∑ t : Fin M, (fiberBoolMass P Q true t * (Real.log (r t : ℝ) - Real.log π1) +
      fiberBoolMass P Q false t * (Real.log (1 - (r t : ℝ)) - Real.log π0))) = _
  linarith [mutualInfoRV_quantizer_eq P Q, hKL_diff]

/-- **Kurkoski–Yedidia Optimal Threshold Quantizer Theorem**: for a binary joint PMF
`P : PMF (Bool × Fin N)` with `M ≠ 0` whose posterior probability `y ↦ condTrueProb P y` is
monotone non-decreasing, every deterministic quantizer `Q : Fin N → Fin M` is dominated in mutual
information (in natural units) by `q.apply` for some ordered threshold quantizer
`q : ThresholdQuantizer N M`. -/
theorem exists_thresholdQuantizer_mutualInfo_ge {N M : ℕ} [NeZero M]
    (P : PMF (Bool × Fin N)) (hmono : Monotone (condTrueProb P)) (Q : Fin N → Fin M) :
    ∃ q : ThresholdQuantizer N M,
      (mutualInfoRV Prod.fst (Q ∘ Prod.snd) P.toMeasure).toReal ≤
        (mutualInfoRV Prod.fst (q.apply ∘ Prod.snd) P.toMeasure).toReal := by
  let qQ := clusterTrueProb P Q
  let perm : Equiv.Perm (Fin M) := Tuple.sort qQ
  let r : Fin M → unitInterval := qQ ∘ perm
  have hr_mono : Monotone r := Tuple.monotone_sort qQ
  let minSet : Fin N → Finset (Fin M) := fun y ↦ Finset.univ.filter fun t : Fin M ↦
    ∀ s : Fin M, binaryKL (condTrueProbUnit P y) (r t) ≤ binaryKL (condTrueProbUnit P y) (r s)
  have hmin_ne : ∀ y : Fin N, (minSet y).Nonempty := fun y ↦
    let ⟨t₀, _, ht₀⟩ := Finset.exists_min_image Finset.univ
      (fun s : Fin M ↦ binaryKL (condTrueProbUnit P y) (r s)) Finset.univ_nonempty
    ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s ↦ ht₀ s (Finset.mem_univ s)⟩⟩
  let Qstar : Fin N → Fin M := fun y ↦ Finset.min' (minSet y) (hmin_ne y)
  have hQstar_min : ∀ (y : Fin N) (s : Fin M),
      binaryKL (condTrueProbUnit P y) (r (Qstar y)) ≤ binaryKL (condTrueProbUnit P y) (r s) :=
    fun y ↦ (Finset.mem_filter.mp (Finset.min'_mem _ (hmin_ne y))).2
  have hQstar_lt : ∀ (y : Fin N) {s : Fin M}, s < Qstar y →
      binaryKL (condTrueProbUnit P y) (r (Qstar y)) < binaryKL (condTrueProbUnit P y) (r s) :=
    fun y {s} hs ↦ lt_of_le_of_ne (hQstar_min y s) fun heq ↦ absurd (Finset.min'_le _ s
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s' ↦ heq ▸ hQstar_min y s'⟩))
      (not_le_of_gt hs)
  have hQstar_mono : Monotone Qstar := by
    intro y₁ y₂ hy; by_contra hlt; push Not at hlt
    rcases eq_or_lt_of_le (hr_mono hlt.le) with heq | hr_lt
    · have h1 := hQstar_lt y₁ hlt; rw [heq] at h1; exact lt_irrefl _ h1
    · exact binaryKL_single_crossing (hmono hy) hr_lt
        (hQstar_lt y₁ hlt) (hQstar_min y₂ (Qstar y₁))
  let q : ThresholdQuantizer N M := ThresholdQuantizer.ofMonotone Qstar
  refine ⟨q, ?_⟩
  rw [show q.apply = Qstar from funext (ThresholdQuantizer.apply_ofMonotone Qstar hQstar_mono)]
  have hQstar_le : ∀ y, binaryKL (condTrueProbUnit P y) (r (Qstar y)) ≤
      binaryKL (condTrueProbUnit P y) (qQ (Q y)) := fun y ↦ by
    simpa [r, qQ] using hQstar_min y (perm.symm (Q y))
  have hQstar_fin : ∀ y : Fin N, (P.map Prod.snd y).toReal ≠ 0 →
      binaryKL (condTrueProbUnit P y) (r (Qstar y)) ≠ ∞ := fun y hy ↦
    ne_top_of_le_ne_top (binaryKL_clusterTrueProb_ne_top P Q y hy) (hQstar_le y)
  have hvar_Q := variational_mutualInfo_identity P Q qQ (binaryKL_clusterTrueProb_ne_top P Q)
  have hvar_Qstar := variational_mutualInfo_identity P Qstar r hQstar_fin
  have hQ_zero :
      (∑ t : Fin M, fiberMass P Q t * (binaryKL (clusterTrueProb P Q t) (qQ t)).toReal) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by
      rw [show qQ t = clusterTrueProb P Q t from rfl, binaryKL_self,
        ENNReal.toReal_zero, mul_zero]
  rw [hQ_zero, sub_zero] at hvar_Q
  have hsum_le : (∑ y : Fin N, (P.map Prod.snd y).toReal *
      ((binaryKL (condTrueProbUnit P y) (priorTrueUnit P)).toReal -
        (binaryKL (condTrueProbUnit P y) (qQ (Q y))).toReal)) ≤
      ∑ y : Fin N, (P.map Prod.snd y).toReal *
        ((binaryKL (condTrueProbUnit P y) (priorTrueUnit P)).toReal -
          (binaryKL (condTrueProbUnit P y) (r (Qstar y))).toReal) :=
    Finset.sum_le_sum fun y _ ↦ by
      by_cases hy : (P.map Prod.snd y).toReal = 0
      · change (P.map Prod.snd y).toReal * _ ≤ (P.map Prod.snd y).toReal * _
        rw [hy, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (sub_le_sub_left (ENNReal.toReal_mono
          (binaryKL_clusterTrueProb_ne_top P Q y hy) (hQstar_le y)) _) ENNReal.toReal_nonneg
  have hnonneg : 0 ≤ ∑ t : Fin M,
      fiberMass P Qstar t * (binaryKL (clusterTrueProb P Qstar t) (r t)).toReal :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (fiberMass_nonneg P Qstar t) ENNReal.toReal_nonneg
  linarith [hvar_Q, hvar_Qstar, hsum_le, hnonneg]

/-- Base-2 Kurkoski–Yedidia optimal threshold quantizer theorem for monotone non-decreasing
posterior probabilities `y ↦ condTrueProb P y`. -/
theorem exists_thresholdQuantizer_mutualInfo_ge_base2 {N M : ℕ} [NeZero M]
    (P : PMF (Bool × Fin N)) (hmono : Monotone (condTrueProb P)) (Q : Fin N → Fin M) :
    ∃ q : ThresholdQuantizer N M,
      mutualInfoRVBase2 Prod.fst (Q ∘ Prod.snd) P.toMeasure ≤
        mutualInfoRVBase2 Prod.fst (q.apply ∘ Prod.snd) P.toMeasure := by
  obtain ⟨q, hq⟩ := exists_thresholdQuantizer_mutualInfo_ge P hmono Q
  exact ⟨q, div_le_div_of_nonneg_right hq (Real.log_pos (by norm_num)).le⟩

/-- **Kurkoski–Yedidia Optimal Threshold Quantizer Theorem (antitone posteriors)**: for a binary
joint PMF `P : PMF (Bool × Fin N)` with `M ≠ 0` whose posterior probability
`y ↦ condTrueProb P y` is antitone, every deterministic quantizer `Q : Fin N → Fin M` is
dominated in mutual information (in natural units) by `q.apply` for some ordered threshold
quantizer `q : ThresholdQuantizer N M`. -/
theorem exists_thresholdQuantizer_mutualInfo_ge_of_antitone {N M : ℕ} [NeZero M]
    (P : PMF (Bool × Fin N)) (hanti : Antitone (condTrueProb P)) (Q : Fin N → Fin M) :
    ∃ q : ThresholdQuantizer N M,
      (mutualInfoRV Prod.fst (Q ∘ Prod.snd) P.toMeasure).toReal ≤
        (mutualInfoRV Prod.fst (q.apply ∘ Prod.snd) P.toMeasure).toReal := by
  let revProd : Bool × Fin N → Bool × Fin N := fun z ↦ (z.1, z.2.rev)
  let P_rev : PMF (Bool × Fin N) := P.map revProd
  have hP_rev_apply : ∀ (b : Bool) (y : Fin N), P_rev (b, y) = P (b, y.rev) := fun b y ↦ by
    rw [PMF.map_apply]
    refine (tsum_eq_single (b, y.rev) fun z hz ↦ ?_).trans (by simp [revProd])
    dsimp [revProd]; split_ifs with heq
    · exfalso; exact hz (Prod.ext (Prod.ext_iff.mp heq).1.symm
        ((Fin.rev_rev z.2).symm.trans (congrArg Fin.rev (Prod.ext_iff.mp heq).2.symm)))
    · rfl
  have hsnd_rev : ∀ y : Fin N, P_rev.map Prod.snd y = P.map Prod.snd y.rev := fun y ↦ by
    rw [PMF.map_snd_apply_fintype, PMF.map_snd_apply_fintype, Fintype.sum_bool,
      Fintype.sum_bool, hP_rev_apply, hP_rev_apply]
  have hmono_rev : Monotone (condTrueProb P_rev) := fun y₁ y₂ hy ↦ by
    simp only [condTrueProb_def, hP_rev_apply, hsnd_rev]; exact hanti (Fin.rev_le_rev.mpr hy)
  obtain ⟨q', hq'⟩ := exists_thresholdQuantizer_mutualInfo_ge P_rev hmono_rev (Q ∘ Fin.rev)
  let f : Fin N → Fin M := fun y ↦ (q'.apply y.rev).rev
  have hf_mono : Monotone f := fun _ _ hy ↦
    Fin.rev_le_rev.mpr (q'.monotone_apply (Fin.rev_le_rev.mpr hy))
  let q : ThresholdQuantizer N M := ThresholdQuantizer.ofMonotone f
  refine ⟨q, ?_⟩
  have hq_apply : q.apply = f := funext (ThresholdQuantizer.apply_ofMonotone f hf_mono)
  have hMI_pull : ∀ (g : Fin N → Fin M),
      mutualInfoRV Prod.fst ((g ∘ Fin.rev) ∘ Prod.snd) P_rev.toMeasure =
        mutualInfoRV Prod.fst (g ∘ Prod.snd) P.toMeasure := fun g ↦ by
    rw [mutualInfoRV_def, mutualInfoRV_def,
      (PMF.toMeasure_map revProd P Measurable.of_discrete).symm,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    congr 2; ext ω <;> simp [revProd]
  have hMI_q' : mutualInfoRV Prod.fst (q'.apply ∘ Prod.snd) P_rev.toMeasure =
      mutualInfoRV Prod.fst ((q'.apply ∘ Fin.rev) ∘ Prod.snd) P.toMeasure :=
    (show ((q'.apply ∘ Fin.rev) ∘ Fin.rev) ∘ (Prod.snd : Bool × Fin N → Fin N) =
      q'.apply ∘ Prod.snd from by ext ω; simp) ▸ hMI_pull (q'.apply ∘ Fin.rev)
  have hrev_le := fun (h : Fin N → Fin M) ↦
    mutualInfoRV_comp_le (X := Prod.fst) (Y := h ∘ Prod.snd) (P := P.toMeasure)
      (f := id) (g := Fin.rev) AEMeasurable.of_discrete AEMeasurable.of_discrete
      Measurable.of_discrete Measurable.of_discrete
  have hMI_inv : mutualInfoRV Prod.fst ((q'.apply ∘ Fin.rev) ∘ Prod.snd) P.toMeasure =
      mutualInfoRV Prod.fst (q.apply ∘ Prod.snd) P.toMeasure :=
    le_antisymm
      ((show (q'.apply ∘ Fin.rev) ∘ Prod.snd = Fin.rev ∘ (q.apply ∘ Prod.snd) from
        funext fun ω ↦ by simp [hq_apply, f]) ▸ hrev_le q.apply)
      ((show q.apply ∘ Prod.snd = Fin.rev ∘ ((q'.apply ∘ Fin.rev) ∘ Prod.snd) from
        funext fun ω ↦ by simp [hq_apply, f]) ▸ hrev_le (q'.apply ∘ Fin.rev))
  rw [← hMI_pull Q, ← hMI_inv, ← hMI_q']; exact hq'

/-- Base-2 Kurkoski–Yedidia optimal threshold quantizer theorem for antitone posterior
probabilities `y ↦ condTrueProb P y`. -/
theorem exists_thresholdQuantizer_mutualInfo_ge_of_antitone_base2 {N M : ℕ} [NeZero M]
    (P : PMF (Bool × Fin N)) (hanti : Antitone (condTrueProb P)) (Q : Fin N → Fin M) :
    ∃ q : ThresholdQuantizer N M,
      mutualInfoRVBase2 Prod.fst (Q ∘ Prod.snd) P.toMeasure ≤
        mutualInfoRVBase2 Prod.fst (q.apply ∘ Prod.snd) P.toMeasure := by
  obtain ⟨q, hq⟩ := exists_thresholdQuantizer_mutualInfo_ge_of_antitone P hanti Q
  exact ⟨q, div_le_div_of_nonneg_right hq (Real.log_pos (by norm_num)).le⟩

/-- **Kurkoski–Yedidia Optimal Threshold Quantizer Theorem (monotone posterior LLRs)**: for a
full-support binary joint PMF `P : PMF (Bool × Fin N)` with `M ≠ 0` and monotone non-decreasing
log-likelihood ratios `y ↦ binaryPosteriorLLR P y`, every deterministic quantizer
`Q : Fin N → Fin M` is dominated in mutual information (in natural units) by `q.apply` for some
ordered threshold quantizer `q : ThresholdQuantizer N M`. -/
theorem exists_thresholdQuantizer_mutualInfo_ge_of_llr_mono {N M : ℕ} [NeZero M]
    (P : PMF (Bool × Fin N))
    (hpos : ∀ y : Fin N, 0 < (P (true, y)).toReal ∧ 0 < (P (false, y)).toReal)
    (hmono : Monotone (binaryPosteriorLLR P)) (Q : Fin N → Fin M) :
    ∃ q : ThresholdQuantizer N M,
      (mutualInfoRV Prod.fst (Q ∘ Prod.snd) P.toMeasure).toReal ≤
        (mutualInfoRV Prod.fst (q.apply ∘ Prod.snd) P.toMeasure).toReal :=
  exists_thresholdQuantizer_mutualInfo_ge_of_antitone P
    (condTrueProb_antitone_of_binaryPosteriorLLR_mono P hpos hmono) Q

/-- Base-2 Kurkoski–Yedidia optimal threshold quantizer theorem for full-support binary joint
distributions with monotone non-decreasing posterior log-likelihood ratios
`y ↦ binaryPosteriorLLR P y`. -/
theorem exists_thresholdQuantizer_mutualInfo_ge_of_llr_mono_base2 {N M : ℕ} [NeZero M]
    (P : PMF (Bool × Fin N))
    (hpos : ∀ y : Fin N, 0 < (P (true, y)).toReal ∧ 0 < (P (false, y)).toReal)
    (hmono : Monotone (binaryPosteriorLLR P)) (Q : Fin N → Fin M) :
    ∃ q : ThresholdQuantizer N M,
      mutualInfoRVBase2 Prod.fst (Q ∘ Prod.snd) P.toMeasure ≤
        mutualInfoRVBase2 Prod.fst (q.apply ∘ Prod.snd) P.toMeasure :=
  exists_thresholdQuantizer_mutualInfo_ge_of_antitone_base2 P
    (condTrueProb_antitone_of_binaryPosteriorLLR_mono P hpos hmono) Q

private lemma measure_eq_of_real_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x : α, μ.real {x} = ν.real {x}) : μ = ν := by
  classical
  let _ : Fintype α := Fintype.ofFinite α; ext s _
  have hs : s = ((Finset.univ.filter (· ∈ s) : Finset α) : Set α) := by ext x; simp
  rw [hs, ← MeasureTheory.sum_measure_singleton (μ := μ),
    ← MeasureTheory.sum_measure_singleton (μ := ν)]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x}),
      ← ENNReal.ofReal_toReal (measure_ne_top ν {x})]
    exact congrArg ENNReal.ofReal (h x)

/-- Strict suboptimality of non-threshold quantization: on `Bool × Fin 4` with full-support joint
weights and strictly increasing posteriors `(1/5, 2/5, 3/5, 4/5)`, the interleaved quantizer
`y ↦ y % 2` is non-threshold and yields strictly smaller mutual information than the threshold
quantizer with boundary `2`. -/
theorem exists_nonThreshold_suboptimal :
    ∃ (P : PMF (Bool × Fin 4)) (Q : Fin 4 → Fin 2) (q : ThresholdQuantizer 4 2),
      Monotone (condTrueProb P) ∧
      (∀ y : Fin 4, 0 < (P (true, y)).toReal ∧ 0 < (P (false, y)).toReal) ∧
      (¬ ∃ q' : ThresholdQuantizer 4 2, q'.apply = Q) ∧
      (mutualInfoRV Prod.fst (Q ∘ Prod.snd) P.toMeasure).toReal <
        (mutualInfoRV Prod.fst (q.apply ∘ Prod.snd) P.toMeasure).toReal := by
  let w : Bool × Fin 4 → ℝ := fun z ↦
    if z.1 then ((z.2.val : ℝ) + 1) / 20 else (4 - (z.2.val : ℝ)) / 20
  have hw_nn : ∀ z, 0 ≤ w z := fun ⟨b, y⟩ ↦ by fin_cases y <;> cases b <;> simp [w] <;> norm_num
  have hw_sum : ∑ z : Bool × Fin 4, ENNReal.ofReal (w z) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hw_nn z, Fintype.sum_prod_type,
      Fintype.sum_bool, Fin.sum_univ_four, Fin.sum_univ_four]; simp [w]; norm_num
  let P : PMF (Bool × Fin 4) := PMF.ofFintype (fun z ↦ ENNReal.ofReal (w z)) hw_sum
  have hP_val : ∀ (b : Bool) (y : Fin 4), (P (b, y)).toReal = w (b, y) := fun b y ↦ by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nn (b, y))]
  have hpos : ∀ y : Fin 4, 0 < (P (true, y)).toReal ∧ 0 < (P (false, y)).toReal := fun y ↦ by
    rw [hP_val, hP_val]; fin_cases y <;> simp [w] <;> norm_num
  have hcond : ∀ y : Fin 4, condTrueProb P y = ((y.val : ℝ) + 1) / 5 := fun y ↦ by
    rw [condTrueProb_def, map_snd_toReal_bool, hP_val, hP_val]
    fin_cases y <;> simp [w] <;> norm_num
  have hmono : Monotone (condTrueProb P) := fun y₁ y₂ hy ↦ by
    rw [hcond y₁, hcond y₂]
    exact div_le_div_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hy) 1) (by norm_num)
  let Q : Fin 4 → Fin 2 := fun y ↦ ⟨y.val % 2, Nat.mod_lt _ (by decide)⟩
  have hQ_nonThresh : ¬ ∃ q' : ThresholdQuantizer 4 2, q'.apply = Q := fun ⟨q', hq'⟩ ↦
    absurd ((hq' ▸ q'.monotone_apply) (by decide : (1 : Fin 4) ≤ 2)) (by decide)
  let q : ThresholdQuantizer 4 2 := {
    τ := ![0, 2, 4], τ_zero := rfl, τ_last := rfl,
    monotone := Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> decide
  }
  have hq_val : ∀ y : Fin 4, q.apply y = if y.val < 2 then 0 else 1 := fun y ↦ by
    fin_cases y <;> rw [q.apply_eq_iff] <;> simp [q]
  refine ⟨P, Q, q, hmono, hpos, hQ_nonThresh, ?_⟩
  let ρQ := P.toMeasure.map (fun ω : Bool × Fin 4 ↦ (ω.1, Q ω.2))
  let ρq := P.toMeasure.map (fun ω : Bool × Fin 4 ↦ (ω.1, q.apply ω.2))
  rw [mutualInfoRV_def, mutualInfoRV_def]; change (mutualInfo ρQ).toReal < (mutualInfo ρq).toReal
  rw [toReal_mutualInfo_eq ρQ, toReal_mutualInfo_eq ρq]
  have hρQ_sing : ∀ (b : Bool) (t : Fin 2), ρQ.real {(b, t)} =
      if b then (if t = 0 then 4 / 20 else 6 / 20) else (if t = 0 then 6 / 20 else 4 / 20) :=
    fun b t ↦ by
      rw [map_quantizer_real_singleton, fiberBoolMass, Fin.sum_univ_four]; simp_rw [hP_val]
      fin_cases t <;> cases b <;> simp [Q, w] <;> norm_num
  have hρq_sing : ∀ (b : Bool) (t : Fin 2), ρq.real {(b, t)} =
      if b then (if t = 0 then 3 / 20 else 7 / 20) else (if t = 0 then 7 / 20 else 3 / 20) :=
    fun b t ↦ by
      rw [map_quantizer_real_singleton, fiberBoolMass, Fin.sum_univ_four]
      simp_rw [hP_val, hq_val]; fin_cases t <;> cases b <;> simp [w] <;> norm_num
  have hfst_eq : ρQ.fst = ρq.fst := measure_eq_of_real_singleton _ _ fun b ↦ by
    simp only [fst_real_singleton_bool, Fin.sum_univ_two, hρQ_sing, hρq_sing]
    cases b <;> norm_num
  have hsnd_eq : ρQ.snd = ρq.snd := measure_eq_of_real_singleton _ _ fun t ↦ by
    simp only [snd_real_singleton_fin, Fintype.sum_bool, hρQ_sing, hρq_sing]
    fin_cases t <;> norm_num
  have hEnt : ∀ (ρ : Measure (Bool × Fin 2)) (a b : ℝ),
      (∀ x t, ρ.real {(x, t)} =
        if x then (if t = 0 then a else b) else (if t = 0 then b else a)) →
      shannonEntropyReal ρ = 2 * Real.negMulLog a + 2 * Real.negMulLog b := fun ρ a b h ↦ by
    rw [shannonEntropyReal_def, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two,
      Fin.sum_univ_two]; simp_rw [h]; simp; ring
  have hconc := fun (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) ↦
    Real.strictConcaveOn_negMulLog.2 (by norm_num : (3 / 20 : ℝ) ∈ Set.Ici 0)
      (by norm_num : (7 / 20 : ℝ) ∈ Set.Ici 0) (by norm_num) ha hb hab
  have hc1 := hconc (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := hconc (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul, show (3 / 4 : ℝ) * (3 / 20) + (1 / 4) * (7 / 20) = 4 / 20 by norm_num,
    show (1 / 4 : ℝ) * (3 / 20) + (3 / 4) * (7 / 20) = 6 / 20 by norm_num] at hc1 hc2
  rw [hfst_eq, hsnd_eq, hEnt ρQ _ _ hρQ_sing, hEnt ρq _ _ hρq_sing]; linarith [hc1, hc2]

end KurkoskiYedidia

end PaperLib.InformationTheory
end
