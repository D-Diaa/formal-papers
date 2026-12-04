module

public import PaperLib.Statistics.Estimation.ProperScore.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimax Optimality of Normalized Maximum Likelihood under Logarithmic Loss

Foundational theory of Shtarkov's Normalized Maximum Likelihood (NML) distribution and its
minimax regret optimality under logarithmic loss, for both finite outcome spaces and continuous
densities on `ℝ`:

1. **Discrete finite-alphabet NML (`PaperLib.Statistics.nmlDist`,
   `PaperLib.Statistics.nmlRegret`)**:
   - Normalized maximum likelihood distribution `nmlDist f y = f y / ∑ y', f y'` and NML regret
     `nmlRegret f = Real.log (∑ y', f y')`, together with probability-simplex membership
     (`PaperLib.Statistics.isProbDist_nmlDist`), strict positivity
     (`PaperLib.Statistics.nmlDist_pos`), and upper bound (`PaperLib.Statistics.nmlDist_le_one`).
   - Pointwise equalizer identity `realLogLoss (nmlDist f) y - realLogLoss f y = nmlRegret f`
     (`PaperLib.Statistics.realLogLoss_nmlDist_sub`) and lower bound `0 ≤ nmlRegret f` whenever
     `f` dominates a probability distribution (`PaperLib.Statistics.one_le_sum_of_probDist_le`,
     `PaperLib.Statistics.nmlRegret_nonneg_of_probDist_le`).
   - Strict minimax optimality and uniqueness of `nmlDist f` under
     `PaperLib.Statistics.realLogLoss` on strictly positive distributions
     (`PaperLib.Statistics.minimax_nmlDist_realLogLoss`,
     `PaperLib.Statistics.exists_realLogLoss_sub_gt_of_ne_nmlDist`) and under
     `PaperLib.Statistics.extLogLoss` on the full simplex without positivity assumptions
     (`PaperLib.Statistics.exists_extLogLoss_gt_of_ne_nmlDist`,
     `PaperLib.Statistics.minimax_nmlDist_extLogLoss`,
     `PaperLib.Statistics.minimax_nmlDist_extLogLoss_of_probDist_le`).
2. **Continuous real-line NML density (`PaperLib.Statistics.nmlDensity`) and Gaussian integral**:
   - Normalized density `nmlDensity f y = f y / ∫ y', f y'`, strict positivity of the normalizing
     integral and unit integral (`PaperLib.Statistics.integral_pos_of_pos`,
     `PaperLib.Statistics.nmlDensity_pos`, `PaperLib.Statistics.integral_nmlDensity`), and
     equalizer identity (`PaperLib.Statistics.nmlDensity_log_sub`).
   - General measurable almost-everywhere minimax optimality
     (`PaperLib.Statistics.minimax_nmlDensity_ae`) and continuous minimax uniqueness
     (`PaperLib.Statistics.minimax_nmlDensity_continuous`).
   - Shifted Gaussian normalization integral (`PaperLib.Statistics.integrable_exp_neg_sub_sq_div`,
     `PaperLib.Statistics.integral_exp_neg_sub_sq_div`).
3. **Concrete examples and boundary counterexample**:
   - Discrete `Fin 2` examples (`PaperLib.Statistics.exists_nontrivial_nmlDist_fin_two`,
     `PaperLib.Statistics.exists_nontrivial_nmlDist_extLogLoss_fin_two`), a continuous Gaussian
     example (`PaperLib.Statistics.exists_nontrivial_nmlDensity_gaussian`), and a counterexample
     showing that dropping positivity under totalized `realLogLoss` breaks minimax optimality
     (`PaperLib.Statistics.exists_realLogLoss_minimax_failure_of_nonpos_fin_two`).

## Main declarations

- `PaperLib.Statistics.nmlDist`, `PaperLib.Statistics.nmlDist_def`,
  `PaperLib.Statistics.nmlDist_apply`, `PaperLib.Statistics.nmlRegret`,
  `PaperLib.Statistics.nmlRegret_def`, `PaperLib.Statistics.isProbDist_nmlDist`,
  `PaperLib.Statistics.nmlDist_pos`, `PaperLib.Statistics.nmlDist_le_one`,
  `PaperLib.Statistics.realLogLoss_nmlDist_sub`, `PaperLib.Statistics.one_le_sum_of_probDist_le`,
  `PaperLib.Statistics.nmlRegret_nonneg_of_probDist_le`.
- `PaperLib.Statistics.exists_realLogLoss_sub_gt_of_ne_nmlDist`,
  `PaperLib.Statistics.worstCaseRegret_nmlDist_realLogLoss`,
  `PaperLib.Statistics.minimax_nmlDist_realLogLoss`.
- `PaperLib.Statistics.extLogLoss_of_nonpos`, `PaperLib.Statistics.extLogLoss_of_pos`,
  `PaperLib.Statistics.extLogLoss_nmlDist_eq_ofReal`,
  `PaperLib.Statistics.exists_extLogLoss_gt_of_ne_nmlDist`,
  `PaperLib.Statistics.extLogLoss_nmlDist_sub`, `PaperLib.Statistics.iSup_extLogLoss_nmlDist_sub`,
  `PaperLib.Statistics.exists_extLogLoss_sub_gt_of_ne_nmlDist`,
  `PaperLib.Statistics.minimax_nmlDist_extLogLoss`,
  `PaperLib.Statistics.minimax_nmlDist_extLogLoss_of_probDist_le`.
- `PaperLib.Statistics.nmlDensity`, `PaperLib.Statistics.nmlDensity_def`,
  `PaperLib.Statistics.nmlDensity_apply`, `PaperLib.Statistics.integral_pos_of_pos`,
  `PaperLib.Statistics.nmlDensity_pos`, `PaperLib.Statistics.integrable_nmlDensity`,
  `PaperLib.Statistics.integral_nmlDensity`, `PaperLib.Statistics.continuous_nmlDensity`,
  `PaperLib.Statistics.nmlDensity_log_sub`, `PaperLib.Statistics.minimax_nmlDensity_ae`,
  `PaperLib.Statistics.minimax_nmlDensity_continuous`.
- `PaperLib.Statistics.integrable_exp_neg_sub_sq_div`,
  `PaperLib.Statistics.integral_exp_neg_sub_sq_div`.
- `PaperLib.Statistics.exists_nontrivial_nmlDist_fin_two`,
  `PaperLib.Statistics.exists_nontrivial_nmlDist_extLogLoss_fin_two`,
  `PaperLib.Statistics.exists_nontrivial_nmlDensity_gaussian`,
  `PaperLib.Statistics.exists_realLogLoss_minimax_failure_of_nonpos_fin_two`.

## References

- P. D. Grünwald, *The Minimum Description Length Principle*, MIT Press, 2007,
  doi:10.7551/mitpress/4643.001.0001.
- J. Rissanen, *Fisher information and stochastic complexity*, IEEE Trans. Inform. Theory, 1996,
  doi:10.1109/18.481776.
- Yu. M. Shtarkov, *Universal sequential coding of single messages*, Problems of Information
  Transmission, 1987, Zbl 0659.94009.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace PaperLib.Statistics

/-! ### 1. Discrete Finite-Alphabet Normalized Maximum Likelihood -/

section DiscreteNML

variable {𝒴 : Type*}

/-- Normalized maximum likelihood (NML) distribution associated to a weight or profile likelihood
function `f : 𝒴 → ℝ` on a finite outcome space `𝒴`, given by
`nmlDist f y = f y / ∑ y' : 𝒴, f y'`. -/
noncomputable def nmlDist [Fintype 𝒴] (f : 𝒴 → ℝ) (y : 𝒴) : ℝ :=
  f y / ∑ y' : 𝒴, f y'

/-- Unapplied definitional unfolding of `PaperLib.Statistics.nmlDist`. -/
lemma nmlDist_def [Fintype 𝒴] (f : 𝒴 → ℝ) :
    nmlDist f = fun y ↦ f y / ∑ y' : 𝒴, f y' := by
  rfl

/-- Pointwise evaluation of `PaperLib.Statistics.nmlDist`. -/
@[grind =]
lemma nmlDist_apply [Fintype 𝒴] (f : 𝒴 → ℝ) (y : 𝒴) :
    nmlDist f y = f y / ∑ y' : 𝒴, f y' := by
  rfl

/-- Shtarkov NML regret (log normalizing constant) `Real.log (∑ y' : 𝒴, f y')` of a profile
likelihood function `f : 𝒴 → ℝ` on a finite outcome space `𝒴`. -/
noncomputable def nmlRegret [Fintype 𝒴] (f : 𝒴 → ℝ) : ℝ :=
  Real.log (∑ y' : 𝒴, f y')

/-- Definitional unfolding of `PaperLib.Statistics.nmlRegret`. -/
lemma nmlRegret_def [Fintype 𝒴] (f : 𝒴 → ℝ) :
    nmlRegret f = Real.log (∑ y' : 𝒴, f y') := by
  rfl

/-- If `f : 𝒴 → ℝ` is pointwise nonnegative and has nonzero total sum, then
`PaperLib.Statistics.nmlDist f` is a probability distribution on `𝒴`. -/
lemma isProbDist_nmlDist [Fintype 𝒴] {f : 𝒴 → ℝ} (hf_nonneg : ∀ y, 0 ≤ f y)
    (hf_sum : ∑ y, f y ≠ 0) :
    IsProbDist (nmlDist f) := by
  rw [isProbDist_iff]
  have hsum_nonneg : 0 ≤ ∑ y : 𝒴, f y := Finset.sum_nonneg fun y _ ↦ hf_nonneg y
  refine ⟨fun y ↦ div_nonneg (hf_nonneg y) hsum_nonneg, ?_⟩
  simp only [nmlDist_apply, ← Finset.sum_div]
  exact div_self hf_sum

/-- If `f : 𝒴 → ℝ` is pointwise nonnegative and strictly positive at some `y : 𝒴`, then
`PaperLib.Statistics.nmlDist f` is a probability distribution on `𝒴`. -/
lemma isProbDist_nmlDist_of_exists_pos [Fintype 𝒴] {f : 𝒴 → ℝ} (hf_nonneg : ∀ y, 0 ≤ f y)
    (hf_pos : ∃ y, 0 < f y) :
    IsProbDist (nmlDist f) := by
  rcases hf_pos with ⟨y₀, hy₀⟩
  have hsum_pos : 0 < ∑ y : 𝒴, f y :=
    Finset.sum_pos' (fun y _ ↦ hf_nonneg y) ⟨y₀, Finset.mem_univ y₀, hy₀⟩
  exact isProbDist_nmlDist hf_nonneg hsum_pos.ne'

/-- If `f : 𝒴 → ℝ` is strictly positive everywhere on a nonempty finite type `𝒴`, then
`PaperLib.Statistics.nmlDist f` is a probability distribution on `𝒴`. -/
lemma isProbDist_nmlDist_of_pos [Fintype 𝒴] [Nonempty 𝒴] {f : 𝒴 → ℝ} (hf_pos : ∀ y, 0 < f y) :
    IsProbDist (nmlDist f) :=
  isProbDist_nmlDist_of_exists_pos (fun y ↦ (hf_pos y).le)
    ⟨Classical.arbitrary 𝒴, hf_pos (Classical.arbitrary 𝒴)⟩

/-- If `f : 𝒴 → ℝ` is strictly positive everywhere on a finite type `𝒴`, then
`PaperLib.Statistics.nmlDist f` is strictly positive everywhere on `𝒴`. -/
lemma nmlDist_pos [Fintype 𝒴] {f : 𝒴 → ℝ} (hf_pos : ∀ y, 0 < f y) (y : 𝒴) :
    0 < nmlDist f y := by
  have hsum_pos : 0 < ∑ y' : 𝒴, f y' :=
    Finset.sum_pos (fun y' _ ↦ hf_pos y') ⟨y, Finset.mem_univ y⟩
  exact div_pos (hf_pos y) hsum_pos

/-- Every coordinate of `PaperLib.Statistics.nmlDist f` is at most `1` whenever `f` is pointwise
nonnegative. -/
lemma nmlDist_le_one [Fintype 𝒴] {f : 𝒴 → ℝ} (hf_nonneg : ∀ y, 0 ≤ f y) (y : 𝒴) :
    nmlDist f y ≤ 1 := by
  rw [nmlDist_apply]
  have hsum_nonneg : 0 ≤ ∑ y' : 𝒴, f y' := Finset.sum_nonneg fun y' _ ↦ hf_nonneg y'
  have hle : f y ≤ ∑ y' : 𝒴, f y' :=
    Finset.single_le_sum (fun y' _ ↦ hf_nonneg y') (Finset.mem_univ y)
  exact div_le_one_of_le₀ hle hsum_nonneg

/-- Equalizer identity for `PaperLib.Statistics.nmlDist`: when `f` is strictly positive
everywhere, the pointwise regret `realLogLoss (nmlDist f) y - realLogLoss f y` is constant in `y`
and equals `PaperLib.Statistics.nmlRegret f`. -/
theorem realLogLoss_nmlDist_sub [Fintype 𝒴] {f : 𝒴 → ℝ} (hf_pos : ∀ y, 0 < f y) (y : 𝒴) :
    realLogLoss (nmlDist f) y - realLogLoss f y = nmlRegret f := by
  have hsum_pos : 0 < ∑ y' : 𝒴, f y' :=
    Finset.sum_pos (fun y' _ ↦ hf_pos y') ⟨y, Finset.mem_univ y⟩
  rw [realLogLoss_def, realLogLoss_def, nmlDist_apply, nmlRegret_def,
    Real.log_div (hf_pos y).ne' hsum_pos.ne']
  ring

/-- Log-likelihood ratio identity `Real.log (f y / nmlDist f y) = nmlRegret f` for strictly
positive `f`. -/
lemma log_div_nmlDist [Fintype 𝒴] {f : 𝒴 → ℝ} (hf_pos : ∀ y, 0 < f y) (y : 𝒴) :
    Real.log (f y / nmlDist f y) = nmlRegret f := by
  have hsum_pos : 0 < ∑ y' : 𝒴, f y' :=
    Finset.sum_pos (fun y' _ ↦ hf_pos y') ⟨y, Finset.mem_univ y⟩
  have hratio : f y / nmlDist f y = ∑ y' : 𝒴, f y' := by
    rw [nmlDist_apply]
    field_simp [(hf_pos y).ne', hsum_pos.ne']
  rw [hratio, nmlRegret_def]

/-- Whenever `f` pointwise dominates a probability distribution `p` on a finite type `𝒴`, the
total normalizing sum `∑ y, f y` is at least `1`. -/
lemma one_le_sum_of_probDist_le [Fintype 𝒴] {p f : 𝒴 → ℝ} (hp : IsProbDist p)
    (hpf : ∀ y, p y ≤ f y) :
    1 ≤ ∑ y : 𝒴, f y := by
  calc
    (1 : ℝ) = ∑ y : 𝒴, p y := hp.sum_eq_one.symm
    _ ≤ ∑ y : 𝒴, f y := Finset.sum_le_sum fun y _ ↦ hpf y

/-- Whenever `f` pointwise dominates a probability distribution `p` on a finite type `𝒴`, the NML
regret `PaperLib.Statistics.nmlRegret f` is nonnegative. -/
lemma nmlRegret_nonneg_of_probDist_le [Fintype 𝒴] {p f : 𝒴 → ℝ}
    (hp : IsProbDist p) (hpf : ∀ y, p y ≤ f y) :
    0 ≤ nmlRegret f := by
  rw [nmlRegret_def]
  exact Real.log_nonneg (one_le_sum_of_probDist_le hp hpf)

private lemma exists_lt_of_sum_eq_ne [Fintype 𝒴] {p q : 𝒴 → ℝ}
    (hsum : ∑ y : 𝒴, p y = ∑ y : 𝒴, q y) (hne : q ≠ p) :
    ∃ y : 𝒴, q y < p y := by
  by_contra! hle
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp hne
  have hlt : p y₀ < q y₀ := lt_of_le_of_ne (hle y₀) (Ne.symm hy₀)
  have hsum_lt : ∑ y : 𝒴, p y < ∑ y : 𝒴, q y :=
    Finset.sum_lt_sum (fun y _ ↦ hle y) ⟨y₀, Finset.mem_univ y₀, hlt⟩
  linarith

/-- Strict pointwise regret domination under `PaperLib.Statistics.realLogLoss`: for any strictly
positive probability distribution `q ≠ nmlDist f`, there exists an outcome `y : 𝒴` where `q` incurs
strictly greater regret than `nmlRegret f`. -/
theorem exists_realLogLoss_sub_gt_of_ne_nmlDist [Fintype 𝒴] {f q : 𝒴 → ℝ}
    (hf_pos : ∀ y, 0 < f y) (hq : IsProbDist q) (hq_pos : ∀ y, 0 < q y)
    (hne : q ≠ nmlDist f) :
    ∃ y : 𝒴, nmlRegret f < realLogLoss q y - realLogLoss f y := by
  have hnonempty : Nonempty 𝒴 := hq.nonempty
  have hnml : IsProbDist (nmlDist f) := isProbDist_nmlDist_of_pos hf_pos
  obtain ⟨y, hy⟩ := exists_lt_of_sum_eq_ne (hnml.sum_eq_one.trans hq.sum_eq_one.symm) hne
  have hlog : Real.log (q y) < Real.log (nmlDist f y) :=
    Real.log_lt_log (hq_pos y) hy
  refine ⟨y, ?_⟩
  simp only [← realLogLoss_nmlDist_sub hf_pos y, realLogLoss_def]
  linarith

/-- Worst-case regret of `PaperLib.Statistics.nmlDist f` under
`PaperLib.Statistics.realLogLoss` equals `PaperLib.Statistics.nmlRegret f`. -/
theorem worstCaseRegret_nmlDist_realLogLoss [Fintype 𝒴] [Nonempty 𝒴] {f : 𝒴 → ℝ}
    (hf_pos : ∀ y, 0 < f y) :
    Finset.univ.sup' Finset.univ_nonempty (fun y ↦ realLogLoss (nmlDist f) y - realLogLoss f y) =
      nmlRegret f := by
  have hconst :
      (fun y ↦ realLogLoss (nmlDist f) y - realLogLoss f y) = fun _ ↦ nmlRegret f := by
    ext y
    exact realLogLoss_nmlDist_sub hf_pos y
  rw [hconst]
  exact Finset.sup'_const _ _

/-- Shtarkov's discrete minimax optimality and uniqueness theorem under
`PaperLib.Statistics.realLogLoss`: for strictly positive `f : 𝒴 → ℝ` on a nonempty finite outcome
space `𝒴`, every strictly positive probability distribution `q` has worst-case regret at least
`nmlRegret f`, with equality if and only if `q = nmlDist f`. -/
theorem minimax_nmlDist_realLogLoss [Fintype 𝒴] [Nonempty 𝒴] {f q : 𝒴 → ℝ}
    (hf_pos : ∀ y, 0 < f y) (hq : IsProbDist q) (hq_pos : ∀ y, 0 < q y) :
    nmlRegret f ≤
      Finset.univ.sup' Finset.univ_nonempty (fun y ↦ realLogLoss q y - realLogLoss f y) ∧
    (Finset.univ.sup' Finset.univ_nonempty (fun y ↦ realLogLoss q y - realLogLoss f y) =
        nmlRegret f ↔
      q = nmlDist f) := by
  by_cases hqe : q = nmlDist f
  · subst hqe
    rw [worstCaseRegret_nmlDist_realLogLoss hf_pos]
    exact ⟨le_rfl, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · obtain ⟨y, hy⟩ := exists_realLogLoss_sub_gt_of_ne_nmlDist hf_pos hq hq_pos hqe
    have hsup_lt :
        nmlRegret f <
          Finset.univ.sup' Finset.univ_nonempty (fun y' ↦ realLogLoss q y' - realLogLoss f y') :=
      lt_of_lt_of_le hy (Finset.le_sup' (fun y' ↦ realLogLoss q y' - realLogLoss f y')
        (Finset.mem_univ y))
    exact ⟨hsup_lt.le, ⟨fun heq ↦ absurd heq hsup_lt.ne', fun h ↦ absurd h hqe⟩⟩

/-- At any nonpositive coordinate `p y ≤ 0`, `PaperLib.Statistics.extLogLoss p y` equals `⊤`. -/
lemma extLogLoss_of_nonpos {p : 𝒴 → ℝ} {y : 𝒴} (hp : p y ≤ 0) :
    extLogLoss p y = ⊤ := by
  rw [extLogLoss_def, ENNReal.ofReal_of_nonpos hp, ENNReal.log_zero]
  simp

/-- At any strictly positive coordinate `0 < p y`, `PaperLib.Statistics.extLogLoss p y` equals
`ENNReal.ofReal (realLogLoss p y)`. -/
lemma extLogLoss_of_pos {p : 𝒴 → ℝ} {y : 𝒴} (hp : 0 < p y) :
    extLogLoss p y = ENNReal.ofReal (realLogLoss p y) := by
  rw [extLogLoss_def, ENNReal.log_ofReal_of_pos hp, realLogLoss_def, ← EReal.coe_neg,
    EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]

/-- At strictly positive `f`, `PaperLib.Statistics.extLogLoss (nmlDist f) y` equals
`ENNReal.ofReal (realLogLoss (nmlDist f) y)`. -/
lemma extLogLoss_nmlDist_eq_ofReal [Fintype 𝒴] {f : 𝒴 → ℝ} (hf_pos : ∀ y, 0 < f y) (y : 𝒴) :
    extLogLoss (nmlDist f) y = ENNReal.ofReal (realLogLoss (nmlDist f) y) :=
  extLogLoss_of_pos (nmlDist_pos hf_pos y)

/-- Pointwise strict dominance under `PaperLib.Statistics.extLogLoss` on the full probability
simplex (with no positivity hypothesis on `q`): if `q ≠ nmlDist f`, there exists `y : 𝒴` where
`extLogLoss (nmlDist f) y < extLogLoss q y`. -/
theorem exists_extLogLoss_gt_of_ne_nmlDist [Fintype 𝒴] {f q : 𝒴 → ℝ}
    (hf_pos : ∀ y, 0 < f y) (hq : IsProbDist q) (hne : q ≠ nmlDist f) :
    ∃ y : 𝒴, extLogLoss (nmlDist f) y < extLogLoss q y := by
  have hnonempty : Nonempty 𝒴 := hq.nonempty
  have hnml : IsProbDist (nmlDist f) := isProbDist_nmlDist_of_pos hf_pos
  obtain ⟨y, hy⟩ := exists_lt_of_sum_eq_ne (hnml.sum_eq_one.trans hq.sum_eq_one.symm) hne
  refine ⟨y, ?_⟩
  rw [extLogLoss_nmlDist_eq_ofReal hf_pos y]
  by_cases hqy : q y ≤ 0
  · rw [extLogLoss_of_nonpos hqy]
    exact ENNReal.ofReal_lt_top
  · have hqy_pos : 0 < q y := lt_of_not_ge hqy
    rw [extLogLoss_of_pos hqy_pos]
    have hlog_lt : realLogLoss (nmlDist f) y < realLogLoss q y := by
      rw [realLogLoss_def, realLogLoss_def]
      linarith [Real.log_lt_log hqy_pos hy]
    have hq_nonneg : 0 ≤ realLogLoss (nmlDist f) y := by
      rw [realLogLoss_def]
      have hle1 : nmlDist f y ≤ 1 := nmlDist_le_one (fun y' ↦ (hf_pos y').le) y
      linarith [Real.log_nonpos (nmlDist_pos hf_pos y).le hle1]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hq_nonneg hlog_lt)).mpr hlog_lt

/-- Extended `[0, ∞]` equalizer identity for `PaperLib.Statistics.nmlDist`: when `0 < f y ≤ 1` for
all `y` and `1 ≤ ∑ y, f y`, the extended regret `extLogLoss (nmlDist f) y - extLogLoss f y` equals
`ENNReal.ofReal (nmlRegret f)` identically in `y`. -/
theorem extLogLoss_nmlDist_sub [Fintype 𝒴] {f : 𝒴 → ℝ} (hf_pos : ∀ y, 0 < f y)
    (hf_le : ∀ y, f y ≤ 1) (hsum : 1 ≤ ∑ y, f y) (y : 𝒴) :
    extLogLoss (nmlDist f) y - extLogLoss f y = ENNReal.ofReal (nmlRegret f) := by
  rw [extLogLoss_nmlDist_eq_ofReal hf_pos y, extLogLoss_of_pos (hf_pos y)]
  have hf_nonneg : 0 ≤ realLogLoss f y := by
    rw [realLogLoss_def]
    linarith [Real.log_nonpos (hf_pos y).le (hf_le y)]
  have hreg_nonneg : 0 ≤ nmlRegret f := by
    rw [nmlRegret_def]
    exact Real.log_nonneg hsum
  have hadd : realLogLoss (nmlDist f) y = realLogLoss f y + nmlRegret f := by
    linarith [realLogLoss_nmlDist_sub hf_pos y]
  rw [hadd, ENNReal.ofReal_add hf_nonneg hreg_nonneg]
  exact ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top

/-- Worst-case extended `[0, ∞]` regret of `PaperLib.Statistics.nmlDist f` equals
`ENNReal.ofReal (nmlRegret f)`. -/
theorem iSup_extLogLoss_nmlDist_sub [Fintype 𝒴] [Nonempty 𝒴] {f : 𝒴 → ℝ}
    (hf_pos : ∀ y, 0 < f y) (hf_le : ∀ y, f y ≤ 1) (hsum : 1 ≤ ∑ y, f y) :
    (⨆ y : 𝒴, extLogLoss (nmlDist f) y - extLogLoss f y) = ENNReal.ofReal (nmlRegret f) := by
  simp_rw [extLogLoss_nmlDist_sub hf_pos hf_le hsum]
  exact iSup_const

/-- Strict pointwise extended `[0, ∞]` regret domination on the full simplex: for any probability
distribution `q ≠ nmlDist f`, there exists `y : 𝒴` where
`ENNReal.ofReal (nmlRegret f) < extLogLoss q y - extLogLoss f y`. -/
theorem exists_extLogLoss_sub_gt_of_ne_nmlDist [Fintype 𝒴] {f q : 𝒴 → ℝ}
    (hf_pos : ∀ y, 0 < f y) (hf_le : ∀ y, f y ≤ 1) (hsum : 1 ≤ ∑ y, f y)
    (hq : IsProbDist q) (hne : q ≠ nmlDist f) :
    ∃ y : 𝒴, ENNReal.ofReal (nmlRegret f) < extLogLoss q y - extLogLoss f y := by
  obtain ⟨y, hy⟩ := exists_extLogLoss_gt_of_ne_nmlDist hf_pos hq hne
  refine ⟨y, ?_⟩
  rw [← extLogLoss_nmlDist_sub hf_pos hf_le hsum y]
  have hle : extLogLoss f y ≤ extLogLoss (nmlDist f) y := by
    rw [extLogLoss_nmlDist_eq_ofReal hf_pos y, extLogLoss_of_pos (hf_pos y)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hreg_nonneg : 0 ≤ nmlRegret f := by
      rw [nmlRegret_def]
      exact Real.log_nonneg hsum
    linarith [realLogLoss_nmlDist_sub hf_pos y]
  by_contra! hsub_le
  have hcontra : extLogLoss q y ≤ extLogLoss (nmlDist f) y := by
    calc
      extLogLoss q y ≤ (extLogLoss q y - extLogLoss f y) + extLogLoss f y := le_tsub_add
      _ ≤ (extLogLoss (nmlDist f) y - extLogLoss f y) + extLogLoss f y := by
        gcongr
      _ = extLogLoss (nmlDist f) y := tsub_add_cancel_of_le hle
  exact not_le_of_gt hy hcontra

/-- Shtarkov's discrete minimax optimality and uniqueness theorem under
`PaperLib.Statistics.extLogLoss` on the full probability simplex (without positivity hypotheses on
`q`): for `0 < f y ≤ 1` with `1 ≤ ∑ y, f y`, every probability distribution `q` has worst-case
extended regret at least `ENNReal.ofReal (nmlRegret f)`, with equality if and only if
`q = nmlDist f`. -/
theorem minimax_nmlDist_extLogLoss [Fintype 𝒴] [Nonempty 𝒴] {f q : 𝒴 → ℝ}
    (hf_pos : ∀ y, 0 < f y) (hf_le : ∀ y, f y ≤ 1) (hsum : 1 ≤ ∑ y, f y)
    (hq : IsProbDist q) :
    ENNReal.ofReal (nmlRegret f) ≤ ⨆ y : 𝒴, (extLogLoss q y - extLogLoss f y) ∧
    ((⨆ y : 𝒴, (extLogLoss q y - extLogLoss f y)) = ENNReal.ofReal (nmlRegret f) ↔
      q = nmlDist f) := by
  by_cases hqe : q = nmlDist f
  · subst hqe
    rw [iSup_extLogLoss_nmlDist_sub hf_pos hf_le hsum]
    exact ⟨le_rfl, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · obtain ⟨y, hy⟩ := exists_extLogLoss_sub_gt_of_ne_nmlDist hf_pos hf_le hsum hq hqe
    have hsup_lt :
        ENNReal.ofReal (nmlRegret f) < ⨆ y' : 𝒴, (extLogLoss q y' - extLogLoss f y') :=
      lt_of_lt_of_le hy (le_iSup (fun y' ↦ extLogLoss q y' - extLogLoss f y') y)
    exact ⟨hsup_lt.le, ⟨fun heq ↦ absurd heq hsup_lt.ne', fun h ↦ absurd h hqe⟩⟩

/-- Corollary of `PaperLib.Statistics.minimax_nmlDist_extLogLoss` under the parametric model
assumption that `f` dominates some probability distribution `p`. -/
theorem minimax_nmlDist_extLogLoss_of_probDist_le [Fintype 𝒴] [Nonempty 𝒴] {p f q : 𝒴 → ℝ}
    (hp : IsProbDist p) (hpf : ∀ y, p y ≤ f y) (hf_pos : ∀ y, 0 < f y)
    (hf_le : ∀ y, f y ≤ 1) (hq : IsProbDist q) :
    ENNReal.ofReal (nmlRegret f) ≤ ⨆ y : 𝒴, (extLogLoss q y - extLogLoss f y) ∧
    ((⨆ y : 𝒴, (extLogLoss q y - extLogLoss f y)) = ENNReal.ofReal (nmlRegret f) ↔
      q = nmlDist f) :=
  minimax_nmlDist_extLogLoss hf_pos hf_le (one_le_sum_of_probDist_le hp hpf) hq

end DiscreteNML

/-! ### 2. Continuous Real-Line NML Density and Gaussian Normalization -/

section ContinuousNML

/-- Continuous normalized maximum likelihood (NML) density `f y / ∫ y' : ℝ, f y'` associated to an
integrable positive profile function `f : ℝ → ℝ` with respect to Lebesgue measure `volume`. -/
noncomputable def nmlDensity (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  f y / ∫ y' : ℝ, f y'

/-- Unapplied definitional unfolding of `PaperLib.Statistics.nmlDensity`. -/
lemma nmlDensity_def (f : ℝ → ℝ) :
    nmlDensity f = fun y ↦ f y / ∫ y' : ℝ, f y' := by
  rfl

/-- Pointwise evaluation of `PaperLib.Statistics.nmlDensity`. -/
@[grind =]
lemma nmlDensity_apply (f : ℝ → ℝ) (y : ℝ) :
    nmlDensity f y = f y / ∫ y' : ℝ, f y' := by
  rfl

/-- Any integrable function `f : ℝ → ℝ` that is strictly positive everywhere has strictly positive
Lebesgue integral `0 < ∫ y : ℝ, f y`. -/
lemma integral_pos_of_pos {f : ℝ → ℝ} (hf_pos : ∀ y, 0 < f y) (hf_int : Integrable f) :
    0 < ∫ y : ℝ, f y := by
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun y ↦ (hf_pos y).le) hf_int]
  have hsupp : Function.support f = Set.univ := by
    ext y
    simp [(hf_pos y).ne']
  rw [hsupp]
  simp

/-- If `f : ℝ → ℝ` is strictly positive everywhere and Lebesgue integrable, then
`PaperLib.Statistics.nmlDensity f` is strictly positive everywhere on `ℝ`. -/
lemma nmlDensity_pos {f : ℝ → ℝ} (hf_pos : ∀ y, 0 < f y) (hf_int : Integrable f) (y : ℝ) :
    0 < nmlDensity f y :=
  div_pos (hf_pos y) (integral_pos_of_pos hf_pos hf_int)

/-- Whenever `f : ℝ → ℝ` is Lebesgue integrable, so is `PaperLib.Statistics.nmlDensity f`. -/
lemma integrable_nmlDensity {f : ℝ → ℝ} (hf_int : Integrable f) :
    Integrable (nmlDensity f) := by
  simpa only [nmlDensity_def] using hf_int.div_const (∫ y' : ℝ, f y')

/-- Whenever `f : ℝ → ℝ` is strictly positive everywhere and Lebesgue integrable,
`PaperLib.Statistics.nmlDensity f` integrates to `1`. -/
lemma integral_nmlDensity {f : ℝ → ℝ} (hf_pos : ∀ y, 0 < f y) (hf_int : Integrable f) :
    ∫ y : ℝ, nmlDensity f y = 1 := by
  simp only [nmlDensity_def, integral_div]
  exact div_self (integral_pos_of_pos hf_pos hf_int).ne'

/-- Whenever `f : ℝ → ℝ` is continuous, so is `PaperLib.Statistics.nmlDensity f`. -/
lemma continuous_nmlDensity {f : ℝ → ℝ} (hf_cont : Continuous f) :
    Continuous (nmlDensity f) := by
  simpa only [nmlDensity_def] using hf_cont.div_const (∫ y' : ℝ, f y')

/-- Continuous equalizer identity: when `f : ℝ → ℝ` is strictly positive everywhere and Lebesgue
integrable, the pointwise logarithmic regret `(-Real.log (nmlDensity f y)) - (-Real.log (f y))`
is constant in `y` and equals `Real.log (∫ y' : ℝ, f y')`. -/
theorem nmlDensity_log_sub {f : ℝ → ℝ} (hf_pos : ∀ y, 0 < f y) (hf_int : Integrable f) (y : ℝ) :
    (-Real.log (nmlDensity f y)) - (-Real.log (f y)) = Real.log (∫ y' : ℝ, f y') := by
  have hZ : 0 < ∫ y' : ℝ, f y' := integral_pos_of_pos hf_pos hf_int
  rw [nmlDensity_apply, Real.log_div (hf_pos y).ne' hZ.ne']
  ring

/-- General measurable (almost-everywhere) continuous-alphabet Shtarkov minimax theorem on `ℝ`:
for any strictly positive integrable `f : ℝ → ℝ` and any strictly positive integrable density
`q : ℝ → ℝ` with `∫ y, q y = 1`:
1. Any almost-everywhere upper bound `M` on `(-Real.log (q y)) - (-Real.log (f y))` satisfies
   `Real.log (∫ y', f y') ≤ M`.
2. Almost-everywhere achievement of `Real.log (∫ y', f y')` characterizes
   `q =ᵐ[volume] nmlDensity f`.
3. If `¬ (q =ᵐ[volume] nmlDensity f)`, there exists `y : ℝ` where `q` incurs strictly greater
   logarithmic regret than `Real.log (∫ y', f y')`. -/
theorem minimax_nmlDensity_ae {f q : ℝ → ℝ} (hf_pos : ∀ y, 0 < f y) (hf_int : Integrable f)
    (hq_pos : ∀ y, 0 < q y) (hq_int : Integrable q) (hq_sum : ∫ y : ℝ, q y = 1) :
    (∀ M : ℝ, (∀ᵐ y ∂volume, (-Real.log (q y)) - (-Real.log (f y)) ≤ M) →
      Real.log (∫ y' : ℝ, f y') ≤ M) ∧
    ((∀ᵐ y ∂volume, (-Real.log (q y)) - (-Real.log (f y)) ≤ Real.log (∫ y' : ℝ, f y')) ↔
      q =ᵐ[volume] nmlDensity f) ∧
    (¬ (q =ᵐ[volume] nmlDensity f) →
      ∃ y : ℝ, Real.log (∫ y' : ℝ, f y') < (-Real.log (q y)) - (-Real.log (f y))) := by
  have hnml_int : Integrable (nmlDensity f) := integrable_nmlDensity hf_int
  have hnml_sum : ∫ y : ℝ, nmlDensity f y = 1 := integral_nmlDensity hf_pos hf_int
  have hM :
      ∀ M : ℝ, (∀ᵐ y ∂volume, (-Real.log (q y)) - (-Real.log (f y)) ≤ M) →
        Real.log (∫ y' : ℝ, f y') ≤ M := by
    intro M hleM
    by_contra! hlt
    set c : ℝ := Real.exp (Real.log (∫ y' : ℝ, f y') - M)
    have hc_gt_one : 1 < c := Real.one_lt_exp_iff.mpr (sub_pos.mpr hlt)
    have hlogc : Real.log c = Real.log (∫ y' : ℝ, f y') - M := Real.log_exp _
    have hae_le : (fun y ↦ c * nmlDensity f y) ≤ᵐ[volume] q := by
      filter_upwards [hleM] with y hy
      have hlog_eq := nmlDensity_log_sub hf_pos hf_int y
      have hc_pos : 0 < c := zero_lt_one.trans hc_gt_one
      have hnml_pos : 0 < nmlDensity f y := nmlDensity_pos hf_pos hf_int y
      have hlog_le : Real.log (c * nmlDensity f y) ≤ Real.log (q y) := by
        rw [Real.log_mul hc_pos.ne' hnml_pos.ne', hlogc]
        linarith
      exact (Real.log_le_log_iff (mul_pos hc_pos hnml_pos) (hq_pos y)).mp hlog_le
    have hint_le : ∫ y : ℝ, c * nmlDensity f y ≤ ∫ y : ℝ, q y :=
      MeasureTheory.integral_mono_ae (hnml_int.const_mul c) hq_int hae_le
    rw [MeasureTheory.integral_const_mul, hnml_sum, hq_sum, mul_one] at hint_le
    linarith
  have hiff :
      (∀ᵐ y ∂volume, (-Real.log (q y)) - (-Real.log (f y)) ≤ Real.log (∫ y' : ℝ, f y')) ↔
        q =ᵐ[volume] nmlDensity f := by
    constructor
    · intro hae
      have hae_le : (fun y ↦ nmlDensity f y) ≤ᵐ[volume] q := by
        filter_upwards [hae] with y hy
        have hlog_eq := nmlDensity_log_sub hf_pos hf_int y
        have hlog_le : Real.log (nmlDensity f y) ≤ Real.log (q y) := by linarith
        exact (Real.log_le_log_iff (nmlDensity_pos hf_pos hf_int y) (hq_pos y)).mp hlog_le
      have hdiff_nonneg : 0 ≤ᵐ[volume] (fun y ↦ q y - nmlDensity f y) := by
        filter_upwards [hae_le] with y hy
        exact sub_nonneg.mpr hy
      have hdiff_zero : ∫ y : ℝ, (q y - nmlDensity f y) = 0 := by
        rw [MeasureTheory.integral_sub hq_int hnml_int, hq_sum, hnml_sum, sub_self]
      have hae_zero : (fun y ↦ q y - nmlDensity f y) =ᵐ[volume] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg
          (hq_int.sub hnml_int)).mp hdiff_zero
      filter_upwards [hae_zero] with y hy
      exact sub_eq_zero.mp hy
    · intro hae_eq
      filter_upwards [hae_eq] with y hy
      rw [hy, nmlDensity_log_sub hf_pos hf_int y]
  refine ⟨hM, hiff, fun hne ↦ ?_⟩
  by_contra! hle
  exact hne (hiff.mp (Filter.Eventually.of_forall hle))

/-- Continuous Shtarkov minimax optimality and uniqueness theorem on `ℝ`: if `f, q : ℝ → ℝ` are
continuous, strictly positive everywhere, and integrable with `∫ y, q y = 1`, then any uniform
upper bound `M` on `(-Real.log (q y)) - (-Real.log (f y))` satisfies `Real.log (∫ y', f y') ≤ M`,
equality holds if and only if `q = nmlDensity f`, and `q ≠ nmlDensity f` implies strict regret
exceedance at some `y : ℝ`. -/
theorem minimax_nmlDensity_continuous {f q : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_pos : ∀ y, 0 < f y) (hf_int : Integrable f) (hq_cont : Continuous q)
    (hq_pos : ∀ y, 0 < q y) (hq_int : Integrable q) (hq_sum : ∫ y : ℝ, q y = 1) :
    (∀ M : ℝ, (∀ y : ℝ, (-Real.log (q y)) - (-Real.log (f y)) ≤ M) →
      Real.log (∫ y' : ℝ, f y') ≤ M) ∧
    ((∀ y : ℝ, (-Real.log (q y)) - (-Real.log (f y)) ≤ Real.log (∫ y' : ℝ, f y')) ↔
      q = nmlDensity f) ∧
    (q ≠ nmlDensity f →
      ∃ y : ℝ, Real.log (∫ y' : ℝ, f y') < (-Real.log (q y)) - (-Real.log (f y))) := by
  obtain ⟨hM_ae, hiff_ae, hne_ae⟩ := minimax_nmlDensity_ae hf_pos hf_int hq_pos hq_int hq_sum
  have hnml_cont : Continuous (nmlDensity f) := continuous_nmlDensity hf_cont
  have hae_iff : (q =ᵐ[volume] nmlDensity f) ↔ q = nmlDensity f :=
    Continuous.ae_eq_iff_eq (μ := volume) hq_cont hnml_cont
  refine ⟨fun M hM ↦ hM_ae M (Filter.Eventually.of_forall hM), ?_, fun hne ↦
    hne_ae (fun hae ↦ hne (hae_iff.mp hae))⟩
  constructor
  · intro hle
    exact hae_iff.mp (hiff_ae.mp (Filter.Eventually.of_forall hle))
  · intro hqe y
    subst hqe
    exact (nmlDensity_log_sub hf_pos hf_int y).le

/-- Lebesgue integrability of the shifted unnormalized Gaussian kernel
`y ↦ Real.exp (-((y - μ) ^ 2) / (2 * v))` for `μ : ℝ` and `0 < v`. -/
lemma integrable_exp_neg_sub_sq_div (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun y : ℝ ↦ Real.exp (-((y - μ) ^ 2) / (2 * v))) := by
  have hb : 0 < (2 * v)⁻¹ := inv_pos.mpr (by positivity)
  have hint : Integrable (fun y : ℝ ↦ Real.exp (-(2 * v)⁻¹ * y ^ 2)) :=
    integrable_exp_neg_mul_sq hb
  have hcomp : Integrable (fun y : ℝ ↦ Real.exp (-(2 * v)⁻¹ * (y - μ) ^ 2)) :=
    hint.comp_sub_right μ
  refine hcomp.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  ring_nf

/-- Normalization integral `∫ y : ℝ, Real.exp (-((y - μ) ^ 2) / (2 * v)) = √(2 * π * v)` for
`μ : ℝ` and `0 < v`. -/
theorem integral_exp_neg_sub_sq_div (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    ∫ y : ℝ, Real.exp (-((y - μ) ^ 2) / (2 * v)) = √(2 * Real.pi * v) := by
  have hrewrite :
      (fun y : ℝ ↦ Real.exp (-((y - μ) ^ 2) / (2 * v))) =
        fun y : ℝ ↦ Real.exp (-(2 * v)⁻¹ * (y - μ) ^ 2) := by
    ext y
    ring_nf
  rw [hrewrite, MeasureTheory.integral_sub_right_eq_self
    (fun y : ℝ ↦ Real.exp (-(2 * v)⁻¹ * y ^ 2)) μ, integral_gaussian]
  congr 1
  field_simp [hv.ne']

end ContinuousNML

/-! ### 3. Concrete Examples and Boundary Counterexample -/

section Examples

/-- Concrete discrete `Fin 2` example with `f = ![1, 2]` and `q = ![1 / 2, 1 / 2]`, exhibiting
strict regret exceedance under both `PaperLib.Statistics.realLogLoss` and
`PaperLib.Statistics.extLogLoss`. -/
theorem exists_nontrivial_nmlDist_fin_two :
    ∃ (f q : Fin 2 → ℝ),
      (∀ y, 0 < f y) ∧
      IsProbDist (nmlDist f) ∧
      IsProbDist q ∧
      (∀ y, 0 < q y) ∧
      q ≠ nmlDist f ∧
      nmlRegret f < realLogLoss q 1 - realLogLoss f 1 ∧
      extLogLoss (nmlDist f) 1 < extLogLoss q 1 := by
  let f : Fin 2 → ℝ := ![1, 2]
  let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hf_pos : ∀ y, 0 < f y := fun y ↦ by fin_cases y <;> norm_num [f]
  have hq_pos : ∀ y, 0 < q y := fun y ↦ by fin_cases y <;> norm_num [q]
  have hnml : IsProbDist (nmlDist f) := isProbDist_nmlDist_of_pos hf_pos
  have hq : IsProbDist q := by
    rw [isProbDist_iff]
    refine ⟨fun y ↦ (hq_pos y).le, ?_⟩
    rw [Fin.sum_univ_two]
    norm_num [q]
  have hsum_f : ∑ y : Fin 2, f y = 3 := by
    rw [Fin.sum_univ_two]
    norm_num [f]
  have hnml1 : nmlDist f 1 = 2 / 3 := by
    rw [nmlDist_apply, hsum_f]
    norm_num [f]
  have hne : q ≠ nmlDist f := fun h ↦ by
    have h1 := congrFun h 1
    rw [hnml1] at h1
    norm_num [q] at h1
  have hreal_lt : nmlRegret f < realLogLoss q 1 - realLogLoss f 1 := by
    have hq1 : q 1 = 1 / 2 := rfl
    simp only [← realLogLoss_nmlDist_sub hf_pos 1, realLogLoss_def, hnml1, hq1]
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 2 / 3)]
  have hext_lt : extLogLoss (nmlDist f) 1 < extLogLoss q 1 := by
    rw [extLogLoss_nmlDist_eq_ofReal hf_pos 1, extLogLoss_of_pos (hq_pos 1)]
    have hq1 : q 1 = 1 / 2 := rfl
    have hlog_lt : realLogLoss (nmlDist f) 1 < realLogLoss q 1 := by
      simp only [realLogLoss_def, hnml1, hq1]
      linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 2 / 3)]
    have hq1_pos : 0 < realLogLoss q 1 := by
      simp only [realLogLoss_def, hq1]
      linarith [Real.log_neg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
    exact (ENNReal.ofReal_lt_ofReal_iff hq1_pos).mpr hlog_lt
  exact ⟨f, q, hf_pos, hnml, hq, hq_pos, hne, hreal_lt, hext_lt⟩

/-- Concrete `Fin 2` example for `PaperLib.Statistics.minimax_nmlDist_extLogLoss` with
`0 < f y ≤ 1` and a boundary competitor `q = PaperLib.ProbabilityTheory.onehot 0` having
`q 1 = 0`, yielding infinite excess regret at `y = 1`. -/
theorem exists_nontrivial_nmlDist_extLogLoss_fin_two :
    ∃ (f q : Fin 2 → ℝ),
      (∀ y, 0 < f y) ∧
      (∀ y, f y ≤ 1) ∧
      1 ≤ ∑ y, f y ∧
      IsProbDist q ∧
      0 < nmlRegret f ∧
      ENNReal.ofReal (nmlRegret f) < extLogLoss q 1 - extLogLoss f 1 := by
  let f : Fin 2 → ℝ := ![1 / 2, 1]
  let q : Fin 2 → ℝ := PaperLib.ProbabilityTheory.onehot 0
  have hf_pos : ∀ y, 0 < f y := fun y ↦ by fin_cases y <;> norm_num [f]
  have hf_le : ∀ y, f y ≤ 1 := fun y ↦ by fin_cases y <;> norm_num [f]
  have hsum_f : ∑ y : Fin 2, f y = 3 / 2 := by
    rw [Fin.sum_univ_two]
    norm_num [f]
  have hsum_ge : 1 ≤ ∑ y : Fin 2, f y := by linarith
  have hq : IsProbDist q := PaperLib.ProbabilityTheory.isProbDist_onehot 0
  have hreg_pos : 0 < nmlRegret f := by
    rw [nmlRegret_def, hsum_f]
    exact Real.log_pos (by norm_num)
  have hext_lt : ENNReal.ofReal (nmlRegret f) < extLogLoss q 1 - extLogLoss f 1 := by
    have hq1 : q 1 ≤ 0 := by simp [q, PaperLib.ProbabilityTheory.onehot_apply]
    rw [extLogLoss_of_nonpos hq1, extLogLoss_of_pos (hf_pos 1),
      ENNReal.top_sub ENNReal.ofReal_ne_top]
    exact ENNReal.ofReal_lt_top
  exact ⟨f, q, hf_pos, hf_le, hsum_ge, hq, hreg_pos, hext_lt⟩

/-- Concrete continuous Gaussian example on `ℝ` with `f y = Real.exp (-y ^ 2 / 2)` (standard
Gaussian NML density `N(0, 1)`) and shifted competitor
`q y = Real.exp (-(y - 1) ^ 2 / 2) / √(2 * π)`, where the regret at `y = 0` strictly exceeds
`Real.log (∫ y', f y')` by `1 / 2`. -/
theorem exists_nontrivial_nmlDensity_gaussian :
    ∃ (f q : ℝ → ℝ),
      Continuous f ∧ (∀ y, 0 < f y) ∧ Integrable f ∧
      Continuous q ∧ (∀ y, 0 < q y) ∧ Integrable q ∧ (∫ y : ℝ, q y = 1) ∧
      q ≠ nmlDensity f ∧
      Real.log (∫ y' : ℝ, f y') < (-Real.log (q 0)) - (-Real.log (f 0)) := by
  let f : ℝ → ℝ := fun y ↦ Real.exp (-y ^ 2 / 2)
  let q : ℝ → ℝ := fun y ↦ Real.exp (-(y - 1) ^ 2 / 2) / √(2 * Real.pi)
  have hf_cont : Continuous f :=
    Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const 2)
  have hf_pos : ∀ y, 0 < f y := fun y ↦ Real.exp_pos _
  have hf_int : Integrable f := by
    have h := integrable_exp_neg_sub_sq_div 0 (v := 1) (by norm_num)
    refine h.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    exact congrArg Real.exp (by ring)
  have hf_integral : ∫ y : ℝ, f y = √(2 * Real.pi) := by
    have h := integral_exp_neg_sub_sq_div 0 (v := 1) (by norm_num)
    have heq : (fun y : ℝ ↦ Real.exp (-((y - 0) ^ 2) / (2 * 1))) = f := by
      ext y
      exact congrArg Real.exp (by ring)
    rw [heq] at h
    simpa [mul_one] using h
  have hsqrt_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hq_cont : Continuous q :=
    (Real.continuous_exp.comp
      (((continuous_id.sub continuous_const).pow 2).neg.div_const 2)).div_const _
  have hq_pos : ∀ y, 0 < q y := fun y ↦ div_pos (Real.exp_pos _) hsqrt_pos
  have hq_num_int : Integrable (fun y : ℝ ↦ Real.exp (-(y - 1) ^ 2 / 2)) := by
    have h := integrable_exp_neg_sub_sq_div 1 (v := 1) (by norm_num)
    refine h.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    exact congrArg Real.exp (by ring)
  have hq_int : Integrable q := hq_num_int.div_const _
  have hq_sum : ∫ y : ℝ, q y = 1 := by
    have h := integral_exp_neg_sub_sq_div 1 (v := 1) (by norm_num)
    have heq :
        (fun y : ℝ ↦ Real.exp (-((y - 1) ^ 2) / (2 * 1))) =
          fun y : ℝ ↦ Real.exp (-(y - 1) ^ 2 / 2) := by
      ext y
      exact congrArg Real.exp (by ring)
    rw [heq] at h
    have h1 : ∫ y : ℝ, Real.exp (-(y - 1) ^ 2 / 2) = √(2 * Real.pi) := by
      simpa [mul_one] using h
    simp only [q, integral_div, h1]
    exact div_self hsqrt_pos.ne'
  have hne : q ≠ nmlDensity f := fun h ↦ by
    have h0 := congrFun h 0
    simp only [q, f, nmlDensity_apply, hf_integral] at h0
    have hdiv : Real.exp (-(0 - 1 : ℝ) ^ 2 / 2) = Real.exp (-0 ^ 2 / 2) :=
      (div_left_inj₀ hsqrt_pos.ne').mp h0
    have harg := Real.exp_injective hdiv
    norm_num at harg
  have hgt : Real.log (∫ y' : ℝ, f y') < (-Real.log (q 0)) - (-Real.log (f 0)) := by
    rw [hf_integral]
    have hq0 : q 0 = Real.exp (-1 / 2) / √(2 * Real.pi) := by
      simp only [q]
      ring_nf
    have hf0 : f 0 = 1 := by simp [f]
    rw [hq0, hf0, Real.log_div (Real.exp_pos _).ne' hsqrt_pos.ne', Real.log_exp, Real.log_one]
    linarith
  exact ⟨f, q, hf_cont, hf_pos, hf_int, hq_cont, hq_pos, hq_int, hq_sum, hne, hgt⟩

/-- Boundary counterexample showing that positivity `(∀ y, 0 < q y)` cannot be dropped from
`PaperLib.Statistics.minimax_nmlDist_realLogLoss`: at `f = ![1, 1]` and
`q = PaperLib.ProbabilityTheory.onehot 0` on `Fin 2`, totalized `Real.log 0 = 0` yields worst-case
regret `0 < Real.log 2 = nmlRegret f`. -/
theorem exists_realLogLoss_minimax_failure_of_nonpos_fin_two :
    ∃ (f q : Fin 2 → ℝ),
      (∀ y, 0 < f y) ∧
      IsProbDist q ∧
      q ≠ nmlDist f ∧
      Finset.univ.sup' Finset.univ_nonempty (fun y ↦ realLogLoss q y - realLogLoss f y) <
        nmlRegret f := by
  let f : Fin 2 → ℝ := ![1, 1]
  let q : Fin 2 → ℝ := PaperLib.ProbabilityTheory.onehot 0
  have hf_pos : ∀ y, 0 < f y := fun y ↦ by fin_cases y <;> norm_num [f]
  have hq : IsProbDist q := PaperLib.ProbabilityTheory.isProbDist_onehot 0
  have hsum_f : ∑ y : Fin 2, f y = 2 := by
    rw [Fin.sum_univ_two]
    norm_num [f]
  have hnml1 : nmlDist f 1 = 1 / 2 := by
    rw [nmlDist_apply, hsum_f]
    norm_num [f]
  have hne : q ≠ nmlDist f := fun h ↦ by
    have h1 := congrFun h 1
    rw [hnml1] at h1
    simp [q, PaperLib.ProbabilityTheory.onehot_apply] at h1
  have hsup_zero :
      Finset.univ.sup' Finset.univ_nonempty (fun y ↦ realLogLoss q y - realLogLoss f y) = 0 := by
    have hzero : ∀ y : Fin 2, realLogLoss q y - realLogLoss f y = 0 := fun y ↦ by
      fin_cases y <;> simp [q, f, realLogLoss_def, PaperLib.ProbabilityTheory.onehot_apply]
    simp only [hzero]
    exact Finset.sup'_const _ _
  have hreg_pos : 0 < nmlRegret f := by
    rw [nmlRegret_def, hsum_f]
    exact Real.log_pos (by norm_num)
  exact ⟨f, q, hf_pos, hq, hne, by rw [hsup_zero]; exact hreg_pos⟩

end Examples

end PaperLib.Statistics
