/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Sequential.EProcess
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Process.StoppedValue

/-!
# Running Maxima of E-Processes and Lookback Adjusters

This module develops pathwise running maxima and infinite-horizon suprema of e-processes together
with the Stieltjes–Tonelli calibration and Choe–Ramdas admissibility theory of lookback
e-process adjusters, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Infinite-horizon suprema and finite-horizon running maxima**:
  `PaperLib.ProbabilityTheory.eProcessSup` and `PaperLib.ProbabilityTheory.runningMaxProcess`,
  adaptedness and measurability, supremum-of-running-maxima identity, the infinite-horizon Ville
  tail bound `P {ω | ENNReal.ofReal c ≤ eProcessSup E ω} ≤ ENNReal.ofReal (1 / c)` (hence
  almost-everywhere finiteness `eProcessSup E ω < ⊤`), and a fair-doubling witness on `Bool` showing
  that the unadjusted running maximum of a unit-mean test martingale need not be an e-process.
- **Lookback sub-adjusters and admissible adjusters**: `PaperLib.ProbabilityTheory.IsSubAdjuster`,
  `PaperLib.ProbabilityTheory.IsAdmissibleAdjuster`, clamped adjustments
  `PaperLib.ProbabilityTheory.adjustENNReal` and `PaperLib.ProbabilityTheory.adjustReal`,
  pointwise linear domination `A (ENNReal.ofReal u) ≤ ENNReal.ofReal u < ⊤` for `1 ≤ u`, Borel
  measurability, and adaptedness.
- **Stieltjes–Tonelli calibration and Choe–Ramdas admissibility**: right-continuous Stieltjes
  regularization (`Monotone.stieltjesFunction`) and Tonelli's theorem calibrate
  `adjustENNReal A M` under any probability measure `P` whenever `M` satisfies Ville's reciprocal
  tail bound, turning `(t, ω) ↦ adjustReal A (runningMaxProcess E t ω)` into an e-process for
  every e-process `E`; moreover, admissible adjusters are characterized as the pointwise-maximal
  sub-adjusters on `[1, ∞]` that diverge to `⊤` as `u → ∞` with `A ⊤ = ⊤`.
- **Canonical admissible adjusters**: closed-form admissibility proofs for the square-root adjuster
  `PaperLib.ProbabilityTheory.sqrtAdjuster` ($A_2(u) = \sqrt{u} - 1$) and logarithmic adjuster
  `PaperLib.ProbabilityTheory.logAdjuster` ($A_1(u) = (u - 1 - \log u) / (\log u)^2$).

## Main definitions

* `PaperLib.ProbabilityTheory.eProcessSup`: pathwise infinite-horizon `ℝ≥0∞` supremum of a
  discrete-time real-valued process.
* `PaperLib.ProbabilityTheory.runningMaxProcess`: finite-horizon pathwise running maximum up to time
  `t`.
* `PaperLib.ProbabilityTheory.IsSubAdjuster`: predicate for maps `A : ℝ≥0∞ → ℝ≥0∞` nondecreasing on
  `[1, ∞]` with `∫⁻ u in Set.Ioi 1, A (ENNReal.ofReal u) / ENNReal.ofReal (u ^ 2) ≤ 1`.
* `PaperLib.ProbabilityTheory.IsAdmissibleAdjuster`: predicate for Choe–Ramdas admissible adjusters.
* `PaperLib.ProbabilityTheory.adjustENNReal`, `PaperLib.ProbabilityTheory.adjustReal`: clamped
  `ℝ≥0∞` and `ℝ`-valued lookback adjustments.
* `PaperLib.ProbabilityTheory.sqrtAdjuster`, `PaperLib.ProbabilityTheory.logAdjuster`: canonical
  square-root and logarithmic admissible adjusters.

## Main results

* `PaperLib.ProbabilityTheory.iSup_ofReal_runningMaxProcess_eq_eProcessSup`,
  `PaperLib.ProbabilityTheory.stronglyAdapted_runningMaxProcess`: adaptedness and supremum identity
  for `runningMaxProcess`.
* `PaperLib.ProbabilityTheory.IsEProcess.measure_le_eProcessSup_le`,
  `PaperLib.ProbabilityTheory.IsEProcess.measureReal_one_div_le_eProcessSup`,
  `PaperLib.ProbabilityTheory.IsEProcess.ae_eProcessSup_lt_top`,
  `PaperLib.ProbabilityTheory.exists_isTestMartingale_not_isEProcess_runningMaxProcess`:
  infinite-horizon Ville tail bounds, a.e. finiteness of `eProcessSup`, and counterexample showing
  unadjusted running maxima need not be e-processes.
* `PaperLib.ProbabilityTheory.IsSubAdjuster.apply_ofReal_le`,
  `PaperLib.ProbabilityTheory.IsSubAdjuster.lintegral_adjustENNReal_le_one`,
  `PaperLib.ProbabilityTheory.IsSubAdjuster.isEVariable_toReal_adjustENNReal`,
  `PaperLib.ProbabilityTheory.IsSubAdjuster.isEProcess_adjustReal_runningMaxProcess`:
  linear domination, Stieltjes–Tonelli calibration, and lookback e-process construction.
* `PaperLib.ProbabilityTheory.isAdmissibleAdjuster_iff_maximal`: Choe–Ramdas maximality
  characterization of admissible adjusters.
* `PaperLib.ProbabilityTheory.isAdmissibleAdjuster_sqrtAdjuster`,
  `PaperLib.ProbabilityTheory.isAdmissibleAdjuster_logAdjuster`: admissibility of `sqrtAdjuster`
  and `logAdjuster`.

## References

* Y. J. Choe and A. Ramdas, *Comparing Sequential Forecasters*, Oper. Res. **72** (2023), no. 4,
  1368–1387, `doi:10.1287/opre.2021.0792`.
* A. Ramdas, P. Grünwald, V. Vovk, and G. Shafer, *Game-Theoretic Statistics and Safe
  Anytime-Valid Inference*, Statist. Sci. **38** (2023), no. 4, 576–601,
  `doi:10.1214/23-sts894`.
* D. Siegmund, *Sequential Analysis: Tests and Confidence Intervals*, Springer Series in
  Statistics, Springer, New York, 1985, `doi:10.1007/978-1-4757-1862-1`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, Cham, 2021,
  `doi:10.1007/978-3-030-61871-1`.

## Tags

e-process, e-variable, running maximum, lookback adjuster, Ville's inequality, sequential testing
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Infinite-horizon supremum and finite-horizon running maxima of processes -/

section RunningMaxima
variable {Ω : Type*}

/-- The pathwise infinite-horizon `ℝ≥0∞` supremum `⨆ n : ℕ, ENNReal.ofReal (E n ω)` of a
discrete-time real-valued process `E : ℕ → Ω → ℝ`. -/
@[expose] noncomputable def eProcessSup (E : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (E n ω)

/-- Function-level unfolding of `eProcessSup`. -/
lemma eProcessSup_def (E : ℕ → Ω → ℝ) :
    eProcessSup E = fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (E n ω) := rfl

/-- Pointwise evaluation of `eProcessSup`. -/
@[grind =] lemma eProcessSup_apply (E : ℕ → Ω → ℝ) (ω : Ω) :
    eProcessSup E ω = ⨆ n : ℕ, ENNReal.ofReal (E n ω) := rfl

/-- Each coordinate `ENNReal.ofReal (E n ω)` is bounded above by `eProcessSup E ω`. -/
lemma le_eProcessSup (E : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ENNReal.ofReal (E n ω) ≤ eProcessSup E ω :=
  le_iSup (fun k ↦ ENNReal.ofReal (E k ω)) n

/-- Monotonicity of `eProcessSup` in the underlying process. -/
@[gcongr]
theorem eProcessSup_mono {E₁ E₂ : ℕ → Ω → ℝ} (h : ∀ n ω, E₁ n ω ≤ E₂ n ω) (ω : Ω) :
    eProcessSup E₁ ω ≤ eProcessSup E₂ ω :=
  iSup_mono fun n ↦ ENNReal.ofReal_le_ofReal (h n ω)

/-- For any strongly adapted real-valued process `E`, `eProcessSup E` is measurable. -/
@[fun_prop]
theorem measurable_eProcessSup {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {E : ℕ → Ω → ℝ}
    (hadp : StronglyAdapted ℱ E) : Measurable (eProcessSup E) :=
  Measurable.iSup fun n ↦ ((hadp n).measurable.mono (ℱ.le n) le_rfl).ennreal_ofReal

/-- The finite-horizon pathwise running maximum `(Finset.Iic t).sup' _ (fun s ↦ E s ω)` of a
discrete-time real-valued process `E : ℕ → Ω → ℝ` up to time `t : ℕ`. -/
@[expose] noncomputable def runningMaxProcess (E : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  (Finset.Iic t).sup' Finset.nonempty_Iic (fun s ↦ E s ω)

/-- Function-level unfolding of `runningMaxProcess`. -/
lemma runningMaxProcess_def (E : ℕ → Ω → ℝ) :
    runningMaxProcess E = fun t ω ↦ (Finset.Iic t).sup' Finset.nonempty_Iic (fun s ↦ E s ω) := rfl

/-- Every value `E s ω` with `s ≤ t` is bounded above by `runningMaxProcess E t ω`. -/
lemma le_runningMaxProcess (E : ℕ → Ω → ℝ) {s t : ℕ} (hst : s ≤ t) (ω : Ω) :
    E s ω ≤ runningMaxProcess E t ω :=
  Finset.le_sup' (fun k ↦ E k ω) (Finset.mem_Iic.mpr hst)

/-- Upper-bound characterization of `runningMaxProcess E t ω ≤ c`. -/
lemma runningMaxProcess_le_iff {E : ℕ → Ω → ℝ} {t : ℕ} {ω : Ω} {c : ℝ} :
    runningMaxProcess E t ω ≤ c ↔ ∀ s ≤ t, E s ω ≤ c := by
  simp only [runningMaxProcess, Finset.sup'_le_iff, Finset.mem_Iic]

/-- At time `0`, `runningMaxProcess E 0 ω = E 0 ω`. -/
@[simp, grind =] lemma runningMaxProcess_zero (E : ℕ → Ω → ℝ) (ω : Ω) :
    runningMaxProcess E 0 ω = E 0 ω :=
  le_antisymm (runningMaxProcess_le_iff.mpr fun s hs ↦ by obtain rfl := Nat.le_zero.mp hs; rfl)
    (le_runningMaxProcess E le_rfl ω)

/-- One-step recursion `runningMaxProcess E (t + 1) ω = max (runningMaxProcess E t ω) (E (t + 1) ω)`
for the finite-horizon running maximum. -/
theorem runningMaxProcess_succ (E : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    runningMaxProcess E (t + 1) ω = max (runningMaxProcess E t ω) (E (t + 1) ω) := by
  refine le_antisymm (runningMaxProcess_le_iff.mpr fun s hs ↦ ?_)
    (max_le (runningMaxProcess_le_iff.mpr fun _ hs ↦
      le_runningMaxProcess E (Nat.le_succ_of_le hs) ω) (le_runningMaxProcess E le_rfl ω))
  rcases Nat.of_le_succ hs with hst | rfl
  · exact (le_runningMaxProcess E hst ω).trans (le_max_left _ _)
  · exact le_max_right _ _

/-- Pathwise monotonicity of `runningMaxProcess` in the horizon index `t`. -/
@[gcongr]
theorem runningMaxProcess_mono (E : ℕ → Ω → ℝ) {s t : ℕ} (hst : s ≤ t) (ω : Ω) :
    runningMaxProcess E s ω ≤ runningMaxProcess E t ω :=
  runningMaxProcess_le_iff.mpr fun _ hks ↦ le_runningMaxProcess E (hks.trans hst) ω

/-- Monotonicity of `runningMaxProcess` in the underlying process. -/
@[gcongr]
theorem runningMaxProcess_mono_process {E₁ E₂ : ℕ → Ω → ℝ} (h : ∀ n ω, E₁ n ω ≤ E₂ n ω)
    (t : ℕ) (ω : Ω) : runningMaxProcess E₁ t ω ≤ runningMaxProcess E₂ t ω :=
  runningMaxProcess_le_iff.mpr fun s hs ↦ (h s ω).trans (le_runningMaxProcess E₂ hs ω)

/-- The running-maximum process of a strongly `ℱ`-adapted process is strongly `ℱ`-adapted. -/
theorem stronglyAdapted_runningMaxProcess {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {E : ℕ → Ω → ℝ} (hadp : StronglyAdapted ℱ E) : StronglyAdapted ℱ (runningMaxProcess E)
  | 0 => funext (runningMaxProcess_zero E) ▸ hadp 0
  | t + 1 => by
      let _ : MeasurableSpace Ω := ℱ (t + 1)
      rw [funext (runningMaxProcess_succ E t)]
      exact ((stronglyAdapted_runningMaxProcess hadp t).mono (ℱ.mono (Nat.le_succ t))).sup
        (hadp (t + 1))

/-- Each coordinate `runningMaxProcess E t` of a strongly adapted process is measurable. -/
@[fun_prop]
theorem measurable_runningMaxProcess {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {E : ℕ → Ω → ℝ} (hadp : StronglyAdapted ℱ E) (t : ℕ) : Measurable (runningMaxProcess E t) :=
  ((stronglyAdapted_runningMaxProcess hadp t).measurable).mono (ℱ.le t) le_rfl

/-- If `E 0` is `P`-almost everywhere nonnegative, every coordinate of `runningMaxProcess E` is
`P`-almost everywhere nonnegative. -/
theorem ae_nonneg_runningMaxProcess {mΩ : MeasurableSpace Ω} {P : Measure Ω} {E : ℕ → Ω → ℝ}
    (hnn : 0 ≤ᵐ[P] E 0) (t : ℕ) : 0 ≤ᵐ[P] runningMaxProcess E t := by
  filter_upwards [hnn] with ω hω using hω.trans (le_runningMaxProcess E (Nat.zero_le t) ω)

/-- At every finite horizon `t : ℕ`, `ENNReal.ofReal (runningMaxProcess E t ω)` is bounded above by
`eProcessSup E ω`. -/
theorem ofReal_runningMaxProcess_le_eProcessSup (E : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    ENNReal.ofReal (runningMaxProcess E t ω) ≤ eProcessSup E ω := by
  obtain ⟨s, _, hs⟩ := (Finset.Iic t).exists_mem_eq_sup' Finset.nonempty_Iic (fun k ↦ E k ω)
  change ENNReal.ofReal ((Finset.Iic t).sup' Finset.nonempty_Iic (fun k ↦ E k ω)) ≤ _
  exact hs ▸ le_eProcessSup E s ω

/-- The supremum over `t : ℕ` of the finite-horizon running maxima equals `eProcessSup E ω`. -/
theorem iSup_ofReal_runningMaxProcess_eq_eProcessSup (E : ℕ → Ω → ℝ) (ω : Ω) :
    (⨆ t : ℕ, ENNReal.ofReal (runningMaxProcess E t ω)) = eProcessSup E ω :=
  le_antisymm (iSup_le fun t ↦ ofReal_runningMaxProcess_le_eProcessSup E t ω)
    (iSup_mono fun _ ↦ ENNReal.ofReal_le_ofReal (le_runningMaxProcess E le_rfl ω))

end RunningMaxima

/-! ### Ville's inequality for `eProcessSup` and failure of unadjusted running maxima -/

section EProcessSupVille
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {E : ℕ → Ω → ℝ}

/-- **Infinite-horizon Ville bound for `eProcessSup` (`ℝ≥0∞` form)**: for any e-process `E` and any
`0 < c`, `P {ω | ENNReal.ofReal c ≤ eProcessSup E ω} ≤ ENNReal.ofReal (1 / c)`. Unlike the
existential event `{∃ n, c ≤ E n ω}`, this bound also covers unattained suprema. -/
theorem IsEProcess.measure_le_eProcessSup_le (h : IsEProcess E ℱ P) {c : ℝ} (hc : 0 < c) :
    P {ω | ENNReal.ofReal c ≤ eProcessSup E ω} ≤ ENNReal.ofReal (1 / c) := by
  obtain ⟨δ, hδmono, hδmem, hδlim⟩ := exists_seq_strictMono_tendsto' hc
  let A : ℕ → Set Ω := fun k ↦ {ω | ENNReal.ofReal (δ k) < eProcessSup E ω}
  have hY : Measurable (eProcessSup E) := measurable_eProcessSup h.stronglyAdapted
  have hA (k : ℕ) : NullMeasurableSet (A k) P :=
    (measurableSet_lt measurable_const hY).nullMeasurableSet
  have hanti : Antitone A := fun _ _ hij _ hω ↦
    (ENNReal.ofReal_le_ofReal (hδmono.monotone hij)).trans_lt hω
  have hbound (k : ℕ) : P (A k) ≤ ENNReal.ofReal (1 / δ k) := by
    have hsub : A k ⊆ {ω | ∃ n : ℕ, δ k ≤ E n ω} := fun ω hω ↦ by
      rw [mem_ofPred_eq, eProcessSup_apply, lt_iSup_iff] at hω
      obtain ⟨n, hn⟩ := hω
      have hpos : 0 < E n ω := ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr (hδmem k).1).trans hn)
      exact ⟨n, ((ENNReal.ofReal_lt_ofReal_iff hpos).mp hn).le⟩
    exact (measure_mono hsub).trans (h.measure_exists_ge_le (hδmem k).1)
  have hA0_ne_top : P (A 0) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound 0)
  have hmeas_lim := tendsto_measure_iInter_atTop hA hanti ⟨0, hA0_ne_top⟩
  have hδ_ofReal : Tendsto (fun k ↦ ENNReal.ofReal (δ k)) atTop (𝓝 (ENNReal.ofReal c)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hδlim
  have hInter : (⋂ k, A k) = {ω | ENNReal.ofReal c ≤ eProcessSup E ω} := by
    ext ω; simp only [mem_iInter, mem_ofPred_eq, A]
    exact ⟨fun hω ↦ le_of_tendsto' hδ_ofReal fun k ↦ (hω k).le,
      fun hω k ↦ ((ENNReal.ofReal_lt_ofReal_iff hc).mpr (hδmem k).2).trans_le hω⟩
  have hrhs_lim : Tendsto (fun k ↦ ENNReal.ofReal (1 / δ k)) atTop (𝓝 (ENNReal.ofReal (1 / c))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.div hδlim hc.ne')
  simpa only [hInter] using le_of_tendsto_of_tendsto' hmeas_lim hrhs_lim hbound

/-- **Infinite-horizon Ville bound for `eProcessSup` (real-measure form)**: for any e-process `E`
and `0 < c`, `P.real {ω | ENNReal.ofReal c ≤ eProcessSup E ω} ≤ 1 / c`. -/
theorem IsEProcess.measureReal_le_eProcessSup_le (h : IsEProcess E ℱ P) {c : ℝ} (hc : 0 < c) :
    P.real {ω | ENNReal.ofReal c ≤ eProcessSup E ω} ≤ 1 / c := by
  rw [measureReal_def, ← ENNReal.toReal_ofReal (one_div_nonneg.mpr hc.le)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (IsEProcess.measure_le_eProcessSup_le h hc)

/-- **Reciprocal level-`1 / α` Ville bound for `eProcessSup` (`ℝ≥0∞` form)**: for any e-process `E`
and `0 < α`, `P {ω | ENNReal.ofReal (1 / α) ≤ eProcessSup E ω} ≤ ENNReal.ofReal α`. -/
theorem IsEProcess.measure_one_div_le_eProcessSup (h : IsEProcess E ℱ P) {α : ℝ} (hα : 0 < α) :
    P {ω | ENNReal.ofReal (1 / α) ≤ eProcessSup E ω} ≤ ENNReal.ofReal α := by
  simpa only [one_div_one_div] using
    IsEProcess.measure_le_eProcessSup_le h (one_div_pos.mpr hα)

/-- **Reciprocal level-`1 / α` Ville bound for `eProcessSup` (real-measure form)**: for any
e-process `E` and `0 < α`, `P.real {ω | ENNReal.ofReal (1 / α) ≤ eProcessSup E ω} ≤ α`. -/
theorem IsEProcess.measureReal_one_div_le_eProcessSup (h : IsEProcess E ℱ P) {α : ℝ} (hα : 0 < α) :
    P.real {ω | ENNReal.ofReal (1 / α) ≤ eProcessSup E ω} ≤ α := by
  simpa only [one_div_one_div] using
    IsEProcess.measureReal_le_eProcessSup_le h (one_div_pos.mpr hα)

/-- The infinite-horizon supremum `eProcessSup E` of any e-process is `P`-almost everywhere
finite. -/
theorem IsEProcess.ae_eProcessSup_lt_top (h : IsEProcess E ℱ P) :
    ∀ᵐ ω ∂P, eProcessSup E ω < ⊤ := by
  rw [ae_iff]
  let B : ℕ → Set Ω := fun k ↦ {ω | ENNReal.ofReal ((k : ℝ) + 1) ≤ eProcessSup E ω}
  have hY : Measurable (eProcessSup E) := measurable_eProcessSup h.stronglyAdapted
  have hB (k : ℕ) : NullMeasurableSet (B k) P :=
    (measurableSet_le measurable_const hY).nullMeasurableSet
  have hanti : Antitone B := fun i j hij _ hω ↦
    (ENNReal.ofReal_le_ofReal (by exact_mod_cast Nat.add_le_add_right hij 1)).trans hω
  have hbound (k : ℕ) : P (B k) ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
    IsEProcess.measure_le_eProcessSup_le h (by positivity)
  have hB0_ne_top : P (B 0) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound 0)
  have hInter : {ω | ¬ eProcessSup E ω < ⊤} = ⋂ k : ℕ, B k := by
    ext ω; simp only [not_lt, top_le_iff, mem_ofPred_eq, mem_iInter]
    refine ⟨fun htop k ↦ ?_, fun hω ↦ ?_⟩
    · change ENNReal.ofReal ((k : ℝ) + 1) ≤ eProcessSup E ω; exact htop ▸ le_top
    · by_contra hne
      obtain ⟨k, hk⟩ := exists_nat_gt (eProcessSup E ω).toReal
      have hle : ENNReal.ofReal ((k : ℝ) + 1) ≤ eProcessSup E ω := hω k
      rw [← ENNReal.ofReal_toReal hne] at hle
      linarith [(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle]
  have hmeas_lim := tendsto_measure_iInter_atTop hB hanti ⟨0, hB0_ne_top⟩
  have hrhs_lim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [hInter, ← nonpos_iff_eq_zero]
  exact le_of_tendsto_of_tendsto' hmeas_lim hrhs_lim hbound

/-- **Unadjusted running maxima fail to be e-processes**: on `Bool` under the fair-coin measure, the
unit-initial fair-doubling test martingale `M` satisfies `M 0 = 1` and `IsTestMartingale M ℱ P`,
yet `runningMaxProcess M` has expectation `3 / 2` at step `1` and hence is not an e-process. -/
theorem exists_isTestMartingale_not_isEProcess_runningMaxProcess :
    Nontrivial Bool ∧
      ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
        (M : ℕ → Bool → ℝ),
        IsProbabilityMeasure P ∧ (∀ b, M 0 b = 1) ∧ IsTestMartingale M ℱ P ∧
        ¬ IsEProcess (runningMaxProcess M) ℱ P := by
  let P : Measure Bool := bernoulliMeasure true false ⟨2⁻¹, by constructor <;> norm_num⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun | 0 => ⊥ | _ + 1 => ⊤
      mono' := fun i j _ ↦ by
        cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; exact le_rfl]
      le' := fun i ↦ by cases i <;> [exact bot_le; exact le_rfl] }
  let M : ℕ → Bool → ℝ := fun | 0, _ => 1 | _ + 1, b => if b then 2 else 0
  have hint_coin (g : Bool → ℝ) : ∫ b, g b ∂P = 2⁻¹ * g true + 2⁻¹ * g false := by
    simp only [P, integral_bernoulliMeasure, smul_eq_mul]; ring
  have hadp : StronglyAdapted ℱ M := fun n ↦ by
    cases n <;> [exact stronglyMeasurable_const;
      exact Measurable.stronglyMeasurable fun _ _ ↦ trivial]
  have hmart : Martingale M ℱ P := by
    refine martingale_of_setIntegral_eq_succ hadp (fun _ ↦ Integrable.of_finite) fun i s hs ↦ ?_
    cases i with
    | zero =>
      change MeasurableSet[⊥] s at hs
      rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
      · simp
      · simp only [setIntegral_univ, M]; rw [integral_const, hint_coin, probReal_univ]; norm_num
    | succ _ => rfl
  have hTM : IsTestMartingale M ℱ P :=
    ⟨hmart, fun n ↦ Eventually.of_forall fun b ↦ by cases n <;> cases b <;> norm_num [M],
      by rw [hint_coin]; norm_num [M]⟩
  have hnot : ¬ IsEProcess (runningMaxProcess M) ℱ P := fun hep ↦ by
    have hle := hep.integral_le_one 1
    rw [hint_coin, runningMaxProcess_succ, runningMaxProcess_succ,
      runningMaxProcess_zero, runningMaxProcess_zero] at hle
    norm_num [M] at hle
  exact ⟨inferInstance, P, ℱ, M, inferInstance, fun _ ↦ rfl, hTM, hnot⟩

end EProcessSupVille

/-! ### Lookback sub-adjusters, admissible adjusters, and clamped adjustment -/

section AdjusterDefs

private lemma measurable_inv_ofReal_sq : Measurable fun t : ℝ ↦ (ENNReal.ofReal (t ^ 2))⁻¹ :=
  (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).inv

private lemma setLIntegral_Ioi_inv_sq {u : ℝ} (hu : 0 < u) :
    ∫⁻ t in Set.Ioi u, (ENNReal.ofReal (t ^ 2))⁻¹ = ENNReal.ofReal (1 / u) := by
  have hlt : (-2 : ℝ) < -1 := by norm_num
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Set.Ioi u) :=
    integrableOn_Ioi_rpow_of_lt hlt hu
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi u)] fun t : ℝ ↦ t ^ (-2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hu.trans ht).le _
  have hcongr : EqOn (fun t : ℝ ↦ (ENNReal.ofReal (t ^ 2))⁻¹)
      (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-2 : ℝ))) (Set.Ioi u) := fun t ht ↦ by
    have ht0 : 0 < t := hu.trans ht
    dsimp only; rw [← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos ht0), Real.rpow_neg ht0.le]; norm_num
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ioi_rpow_of_lt hlt hu]
  congr 1; rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; ring

/-- A *sub-adjuster* is a map `A : ℝ≥0∞ → ℝ≥0∞` that is nondecreasing on `[1, ∞]` and satisfies the
calibration bound `∫⁻ u in Set.Ioi (1 : ℝ), A (ENNReal.ofReal u) / ENNReal.ofReal (u ^ 2) ≤ 1`. -/
@[expose] def IsSubAdjuster (A : ℝ≥0∞ → ℝ≥0∞) : Prop :=
  MonotoneOn A (Set.Ici 1) ∧
    ∫⁻ u in Set.Ioi (1 : ℝ), A (ENNReal.ofReal u) / ENNReal.ofReal (u ^ 2) ≤ 1

/-- Definitional equality for `IsSubAdjuster`. -/
lemma isSubAdjuster_def (A : ℝ≥0∞ → ℝ≥0∞) : IsSubAdjuster A = (MonotoneOn A (Set.Ici 1) ∧
    ∫⁻ u in Set.Ioi (1 : ℝ), A (ENNReal.ofReal u) / ENNReal.ofReal (u ^ 2) ≤ 1) := rfl

/-- Characterization of `IsSubAdjuster` by monotonicity on `[1, ∞]` and the `u⁻²` calibration
integral bound. -/
lemma isSubAdjuster_iff {A : ℝ≥0∞ → ℝ≥0∞} : IsSubAdjuster A ↔ MonotoneOn A (Set.Ici 1) ∧
    ∫⁻ u in Set.Ioi (1 : ℝ), A (ENNReal.ofReal u) / ENNReal.ofReal (u ^ 2) ≤ 1 := Iff.rfl

/-- Every sub-adjuster is nondecreasing on `[1, ∞]`. -/
protected lemma IsSubAdjuster.monotoneOn {A : ℝ≥0∞ → ℝ≥0∞} (h : IsSubAdjuster A) :
    MonotoneOn A (Set.Ici 1) := h.1

/-- Every sub-adjuster satisfies the `u⁻²` calibration integral bound `≤ 1`. -/
protected lemma IsSubAdjuster.lintegral_le_one {A : ℝ≥0∞ → ℝ≥0∞} (h : IsSubAdjuster A) :
    ∫⁻ u in Set.Ioi (1 : ℝ), A (ENNReal.ofReal u) / ENNReal.ofReal (u ^ 2) ≤ 1 := h.2

/-- **Pointwise linear upper bound for sub-adjusters**: for every `1 ≤ u`,
`A (ENNReal.ofReal u) ≤ ENNReal.ofReal u`. -/
theorem IsSubAdjuster.apply_ofReal_le {A : ℝ≥0∞ → ℝ≥0∞} (h : IsSubAdjuster A) {u : ℝ}
    (hu : 1 ≤ u) : A (ENNReal.ofReal u) ≤ ENNReal.ofReal u := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hmul_le : A (ENNReal.ofReal u) * ENNReal.ofReal (1 / u) ≤ 1 :=
    calc A (ENNReal.ofReal u) * ENNReal.ofReal (1 / u)
        = ∫⁻ t in Set.Ioi u, A (ENNReal.ofReal u) * (ENNReal.ofReal (t ^ 2))⁻¹ := by
          rw [← setLIntegral_Ioi_inv_sq hu0, lintegral_const_mul _ measurable_inv_ofReal_sq]
      _ ≤ ∫⁻ t in Set.Ioi u, A (ENNReal.ofReal t) / ENNReal.ofReal (t ^ 2) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
          rw [← div_eq_mul_inv]
          exact ENNReal.div_le_div_right (h.monotoneOn (ENNReal.one_le_ofReal.mpr hu)
            (ENNReal.one_le_ofReal.mpr (hu.trans ht.le)) (ENNReal.ofReal_le_ofReal ht.le)) _
      _ ≤ ∫⁻ t in Set.Ioi (1 : ℝ), A (ENNReal.ofReal t) / ENNReal.ofReal (t ^ 2) :=
          lintegral_mono_set (Ioi_subset_Ioi hu)
      _ ≤ 1 := h.lintegral_le_one
  have hinv_cancel : ENNReal.ofReal (1 / u) * ENNReal.ofReal u = 1 := by
    rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr hu0.le), one_div_mul_cancel hu0.ne',
      ENNReal.ofReal_one]
  calc A (ENNReal.ofReal u)
      = (A (ENNReal.ofReal u) * ENNReal.ofReal (1 / u)) * ENNReal.ofReal u := by
        rw [mul_assoc, hinv_cancel, mul_one]
    _ ≤ 1 * ENNReal.ofReal u := by gcongr
    _ = ENNReal.ofReal u := one_mul _

/-- Every sub-adjuster takes finite values `A (ENNReal.ofReal u) < ⊤` on `[1, ∞)`. -/
theorem IsSubAdjuster.apply_ofReal_lt_top {A : ℝ≥0∞ → ℝ≥0∞} (h : IsSubAdjuster A) {u : ℝ}
    (hu : 1 ≤ u) : A (ENNReal.ofReal u) < ⊤ :=
  (h.apply_ofReal_le hu).trans_lt ENNReal.ofReal_lt_top

/-- An *admissible adjuster* (in the sense of Choe and Ramdas) is a map `A : ℝ≥0∞ → ℝ≥0∞` that is
nondecreasing on `[1, ∞]`, right-continuous on `[1, ∞)`, diverges to `⊤` as `u → ∞` with `A ⊤ = ⊤`,
and satisfies `∫⁻ u in Set.Ioi (1 : ℝ), A (ENNReal.ofReal u) / ENNReal.ofReal (u ^ 2) = 1`. -/
@[expose] def IsAdmissibleAdjuster (A : ℝ≥0∞ → ℝ≥0∞) : Prop :=
  MonotoneOn A (Set.Ici 1) ∧
    (∀ u : ℝ, 1 ≤ u → ContinuousWithinAt (fun v : ℝ ↦ A (ENNReal.ofReal v)) (Set.Ici u) u) ∧
    Tendsto (fun u : ℝ ↦ A (ENNReal.ofReal u)) atTop (𝓝 ⊤) ∧ A ⊤ = ⊤ ∧
    ∫⁻ u in Set.Ioi (1 : ℝ), A (ENNReal.ofReal u) / ENNReal.ofReal (u ^ 2) = 1

/-- Definitional equality for `IsAdmissibleAdjuster`. -/
lemma isAdmissibleAdjuster_def (A : ℝ≥0∞ → ℝ≥0∞) : IsAdmissibleAdjuster A =
    (MonotoneOn A (Set.Ici 1) ∧
      (∀ u : ℝ, 1 ≤ u → ContinuousWithinAt (fun v : ℝ ↦ A (ENNReal.ofReal v)) (Set.Ici u) u) ∧
      Tendsto (fun u : ℝ ↦ A (ENNReal.ofReal u)) atTop (𝓝 ⊤) ∧ A ⊤ = ⊤ ∧
      ∫⁻ u in Set.Ioi (1 : ℝ), A (ENNReal.ofReal u) / ENNReal.ofReal (u ^ 2) = 1) := rfl

/-- Characterization of `IsAdmissibleAdjuster`. -/
lemma isAdmissibleAdjuster_iff {A : ℝ≥0∞ → ℝ≥0∞} : IsAdmissibleAdjuster A ↔
    MonotoneOn A (Set.Ici 1) ∧
      (∀ u : ℝ, 1 ≤ u → ContinuousWithinAt (fun v : ℝ ↦ A (ENNReal.ofReal v)) (Set.Ici u) u) ∧
      Tendsto (fun u : ℝ ↦ A (ENNReal.ofReal u)) atTop (𝓝 ⊤) ∧ A ⊤ = ⊤ ∧
      ∫⁻ u in Set.Ioi (1 : ℝ), A (ENNReal.ofReal u) / ENNReal.ofReal (u ^ 2) = 1 := Iff.rfl

/-- Every admissible adjuster is nondecreasing on `[1, ∞]`. -/
protected lemma IsAdmissibleAdjuster.monotoneOn {A : ℝ≥0∞ → ℝ≥0∞} (h : IsAdmissibleAdjuster A) :
    MonotoneOn A (Set.Ici 1) := h.1

/-- Every admissible adjuster is right-continuous on `[1, ∞)`. -/
protected lemma IsAdmissibleAdjuster.continuousWithinAt {A : ℝ≥0∞ → ℝ≥0∞}
    (h : IsAdmissibleAdjuster A) {u : ℝ} (hu : 1 ≤ u) :
    ContinuousWithinAt (fun v : ℝ ↦ A (ENNReal.ofReal v)) (Set.Ici u) u :=
  let ⟨_, hcont, _⟩ := h; hcont u hu

/-- Every admissible adjuster tends to `⊤` as `u → ∞`. -/
protected lemma IsAdmissibleAdjuster.tendsto_atTop {A : ℝ≥0∞ → ℝ≥0∞} (h : IsAdmissibleAdjuster A) :
    Tendsto (fun u : ℝ ↦ A (ENNReal.ofReal u)) atTop (𝓝 ⊤) :=
  let ⟨_, _, htend, _⟩ := h; htend

/-- Every admissible adjuster satisfies `A ⊤ = ⊤`. -/
protected lemma IsAdmissibleAdjuster.apply_top {A : ℝ≥0∞ → ℝ≥0∞} (h : IsAdmissibleAdjuster A) :
    A ⊤ = ⊤ :=
  let ⟨_, _, _, htop, _⟩ := h; htop

/-- Every admissible adjuster achieves exact unit calibration `∫⁻ u in Set.Ioi 1, A(u)/u² = 1`. -/
protected lemma IsAdmissibleAdjuster.lintegral_eq_one {A : ℝ≥0∞ → ℝ≥0∞}
    (h : IsAdmissibleAdjuster A) :
    ∫⁻ u in Set.Ioi (1 : ℝ), A (ENNReal.ofReal u) / ENNReal.ofReal (u ^ 2) = 1 :=
  let ⟨_, _, _, _, hlint⟩ := h; hlint

/-- Every admissible adjuster is a sub-adjuster. -/
protected theorem IsAdmissibleAdjuster.isSubAdjuster {A : ℝ≥0∞ → ℝ≥0∞}
    (h : IsAdmissibleAdjuster A) : IsSubAdjuster A := ⟨h.monotoneOn, h.lintegral_eq_one.le⟩

/-- Clamped `ℝ≥0∞` lookback adjustment `adjustENNReal A x = A (max 1 x)`. -/
@[expose] noncomputable def adjustENNReal (A : ℝ≥0∞ → ℝ≥0∞) (x : ℝ≥0∞) : ℝ≥0∞ := A (max 1 x)

/-- Function-level unfolding of `adjustENNReal`. -/
lemma adjustENNReal_def (A : ℝ≥0∞ → ℝ≥0∞) : adjustENNReal A = fun x ↦ A (max 1 x) := rfl

/-- On `[1, ∞]`, `adjustENNReal A x` agrees with `A x`. -/
lemma adjustENNReal_of_one_le (A : ℝ≥0∞ → ℝ≥0∞) {x : ℝ≥0∞} (hx : 1 ≤ x) :
    adjustENNReal A x = A x := by rw [adjustENNReal, max_eq_right hx]

/-- Value of `adjustENNReal A` at `⊤`. -/
@[simp, grind =] lemma adjustENNReal_top (A : ℝ≥0∞ → ℝ≥0∞) : adjustENNReal A ⊤ = A ⊤ := by
  simp only [adjustENNReal, le_top, max_eq_right]

/-- Value of `adjustENNReal A` at `1`. -/
@[simp, grind =] lemma adjustENNReal_one (A : ℝ≥0∞ → ℝ≥0∞) : adjustENNReal A 1 = A 1 := by
  simp only [adjustENNReal, max_self]

/-- Clamped real-valued lookback adjustment
`adjustReal A x = (adjustENNReal A (ENNReal.ofReal x)).toReal`. -/
@[expose] noncomputable def adjustReal (A : ℝ≥0∞ → ℝ≥0∞) (x : ℝ) : ℝ :=
  (adjustENNReal A (ENNReal.ofReal x)).toReal

/-- Function-level unfolding of `adjustReal`. -/
lemma adjustReal_def (A : ℝ≥0∞ → ℝ≥0∞) :
    adjustReal A = fun x ↦ (adjustENNReal A (ENNReal.ofReal x)).toReal := rfl

/-- For `1 ≤ x`, `adjustReal A x = (A (ENNReal.ofReal x)).toReal`. -/
@[simp, grind =] lemma adjustReal_of_one_le (A : ℝ≥0∞ → ℝ≥0∞) {x : ℝ} (hx : 1 ≤ x) :
    adjustReal A x = (A (ENNReal.ofReal x)).toReal := by
  rw [adjustReal, adjustENNReal_of_one_le _ (ENNReal.one_le_ofReal.mpr hx)]

/-- `adjustReal A x` is everywhere nonnegative. -/
lemma adjustReal_nonneg (A : ℝ≥0∞ → ℝ≥0∞) (x : ℝ) : 0 ≤ adjustReal A x := ENNReal.toReal_nonneg

private lemma max_one_ofReal_eq (x : ℝ) :
    max (1 : ℝ≥0∞) (ENNReal.ofReal x) = ENNReal.ofReal (max 1 x) := by
  rcases le_total 1 x with hx | hx
  · rw [max_eq_right hx, max_eq_right (ENNReal.one_le_ofReal.mpr hx)]
  · rw [max_eq_left hx, max_eq_left (ENNReal.ofReal_le_one.mpr hx), ENNReal.ofReal_one]

/-- When `A` is nondecreasing on `Set.Ici 1`, `adjustENNReal A` is monotone on `ℝ≥0∞`. -/
theorem adjustENNReal_mono {A : ℝ≥0∞ → ℝ≥0∞} (hmono : MonotoneOn A (Set.Ici 1)) :
    Monotone (adjustENNReal A) := fun x y hxy ↦
  hmono (le_max_left 1 x) (le_max_left 1 y) (max_le_max_left 1 hxy)

/-- When `A` is nondecreasing on `Set.Ici 1` and finite on `[1, ∞)`, `adjustReal A` is monotone on
`ℝ`. -/
theorem adjustReal_mono {A : ℝ≥0∞ → ℝ≥0∞} (hmono : MonotoneOn A (Set.Ici 1))
    (hfin : ∀ u : ℝ, 1 ≤ u → A (ENNReal.ofReal u) < ⊤) : Monotone (adjustReal A) := fun _ y hxy ↦ by
  have hy_ne_top : adjustENNReal A (ENNReal.ofReal y) ≠ ⊤ := by
    rw [adjustENNReal, max_one_ofReal_eq]; exact (hfin (max 1 y) (le_max_left 1 y)).ne
  exact ENNReal.toReal_mono hy_ne_top (adjustENNReal_mono hmono (ENNReal.ofReal_le_ofReal hxy))

/-- When `A` is nondecreasing on `Set.Ici 1`, `adjustENNReal A` is Borel measurable. -/
@[fun_prop]
theorem measurable_adjustENNReal {A : ℝ≥0∞ → ℝ≥0∞} (hmono : MonotoneOn A (Set.Ici 1)) :
    Measurable (adjustENNReal A) := (adjustENNReal_mono hmono).measurable

/-- When `A` is nondecreasing on `Set.Ici 1`, `adjustReal A` is Borel measurable. -/
@[fun_prop]
theorem measurable_adjustReal {A : ℝ≥0∞ → ℝ≥0∞} (hmono : MonotoneOn A (Set.Ici 1)) :
    Measurable (adjustReal A) :=
  ((measurable_adjustENNReal hmono).comp ENNReal.measurable_ofReal).ennreal_toReal

/-- Applying `adjustReal A` coordinatewise to a strongly adapted process preserves
`StronglyAdapted` whenever `A` is nondecreasing on `Set.Ici 1`. -/
theorem stronglyAdapted_adjustReal {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {A : ℝ≥0∞ → ℝ≥0∞} (hmono : MonotoneOn A (Set.Ici 1)) {X : ℕ → Ω → ℝ}
    (hadp : StronglyAdapted ℱ X) : StronglyAdapted ℱ (fun t ω ↦ adjustReal A (X t ω)) := fun t ↦ by
  let _ : MeasurableSpace Ω := ℱ t
  exact ((measurable_adjustReal hmono).comp (hadp t).measurable).stronglyMeasurable

end AdjusterDefs

/-! ### Stieltjes–Tonelli calibration and Choe–Ramdas admissibility characterization -/

section StieltjesTonelliCalibration

private noncomputable def subAdjusterBase (A : ℝ≥0∞ → ℝ≥0∞) (u : ℝ) : ℝ :=
  if u < 1 then 0 else (A (ENNReal.ofReal u)).toReal

private lemma monotone_subAdjusterBase {A : ℝ≥0∞ → ℝ≥0∞} (hA : IsSubAdjuster A) :
    Monotone (subAdjusterBase A) := fun x y hxy ↦ by
  simp only [subAdjusterBase]; split_ifs with hx hy hy
  · exact le_rfl
  · exact ENNReal.toReal_nonneg
  · linarith
  · push Not at hx hy
    exact ENNReal.toReal_mono (hA.apply_ofReal_lt_top hy).ne
      (hA.monotoneOn (ENNReal.one_le_ofReal.mpr hx) (ENNReal.one_le_ofReal.mpr hy)
        (ENNReal.ofReal_le_ofReal hxy))

private noncomputable def subAdjusterStieltjes {A : ℝ≥0∞ → ℝ≥0∞} (hA : IsSubAdjuster A) :
    StieltjesFunction ℝ := (monotone_subAdjusterBase hA).stieltjesFunction

private lemma subAdjusterBase_le_stieltjes {A : ℝ≥0∞ → ℝ≥0∞} (hA : IsSubAdjuster A) (u : ℝ) :
    subAdjusterBase A u ≤ subAdjusterStieltjes hA u :=
  (monotone_subAdjusterBase hA).le_rightLim le_rfl

private lemma subAdjusterStieltjes_eq_zero_of_lt_one {A : ℝ≥0∞ → ℝ≥0∞} (hA : IsSubAdjuster A)
    {u : ℝ} (hu : u < 1) : subAdjusterStieltjes hA u = 0 := by
  have hle : subAdjusterStieltjes hA u ≤ subAdjusterBase A ((u + 1) / 2) :=
    (monotone_subAdjusterBase hA).rightLim_le (by linarith)
  have h0 : subAdjusterBase A ((u + 1) / 2) = 0 := by
    simp only [subAdjusterBase, ite_eq_left_iff, not_lt]
    intro hge; linarith
  have hnn : 0 ≤ subAdjusterStieltjes hA u :=
    (by simp only [subAdjusterBase, hu, ↓reduceIte, le_refl] : 0 ≤ subAdjusterBase A u).trans
      (subAdjusterBase_le_stieltjes hA u)
  linarith

private lemma leftLim_subAdjusterStieltjes_one {A : ℝ≥0∞ → ℝ≥0∞} (hA : IsSubAdjuster A) :
    Function.leftLim (subAdjusterStieltjes hA) 1 = 0 := by
  have _ : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with u hu
    using (subAdjusterStieltjes_eq_zero_of_lt_one hA hu).symm

private lemma measure_restrict_Ici_subAdjusterStieltjes_Iic {A : ℝ≥0∞ → ℝ≥0∞}
    (hA : IsSubAdjuster A) (x : ℝ) :
    ((subAdjusterStieltjes hA).measure.restrict (Set.Ici 1)) (Set.Iic x) =
      ENNReal.ofReal (subAdjusterStieltjes hA x) := by
  rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ici, StieltjesFunction.measure_Icc,
    leftLim_subAdjusterStieltjes_one hA, sub_zero]

private lemma ae_ofReal_subAdjusterStieltjes_eq {A : ℝ≥0∞ → ℝ≥0∞} (hA : IsSubAdjuster A) :
    ∀ᵐ u ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ENNReal.ofReal (subAdjusterStieltjes hA u) = A (ENNReal.ofReal u) := by
  have hnull : volume {u : ℝ | ¬ ContinuousAt (subAdjusterBase A) u} = 0 :=
    Set.Countable.measure_zero (monotone_subAdjusterBase hA).countable_not_continuousAt volume
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (ae_iff.mpr hnull)]
    with u hu hcont
  have hfeq : subAdjusterStieltjes hA u = subAdjusterBase A u :=
    (monotone_subAdjusterBase hA).continuousWithinAt_Ioi_iff_rightLim_eq.mp hcont.continuousWithinAt
  rw [hfeq, subAdjusterBase, ite_eq_right (not_lt.mpr hu.out.le),
    ENNReal.ofReal_toReal (hA.apply_ofReal_lt_top hu.out.le).ne]

private lemma lintegral_inv_subAdjusterStieltjes {A : ℝ≥0∞ → ℝ≥0∞} (hA : IsSubAdjuster A) :
    ∫⁻ u, ENNReal.ofReal (1 / u) ∂((subAdjusterStieltjes hA).measure.restrict (Set.Ici 1)) =
      ∫⁻ t in Set.Ioi (1 : ℝ), A (ENNReal.ofReal t) / ENNReal.ofReal (t ^ 2) := by
  let μf : Measure ℝ := (subAdjusterStieltjes hA).measure.restrict (Set.Ici 1)
  let ν : Measure ℝ := volume.restrict (Set.Ioi 1)
  let K : ℝ → ℝ → ℝ≥0∞ := fun u t ↦ if u ≤ t then (ENNReal.ofReal (t ^ 2))⁻¹ else 0
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite measurableSet_le'
      ((ENNReal.measurable_ofReal.comp (measurable_snd.pow_const 2)).inv) measurable_const
  have hlhs : ∫⁻ u, ENNReal.ofReal (1 / u) ∂μf = ∫⁻ u, (∫⁻ t, K u t ∂ν) ∂μf := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u (hu : 1 ≤ u)
    have h1 : (fun t ↦ K u t) = (Set.Ici u).indicator fun t ↦ (ENNReal.ofReal (t ^ 2))⁻¹ := by
      ext t; simp only [K, Set.indicator_apply, Set.mem_Ici]
    have hset : (volume.restrict (Set.Ioi (1 : ℝ))).restrict (Set.Ici u) =
        volume.restrict (Set.Ioi u) := by
      rw [Measure.restrict_restrict measurableSet_Ici,
        Measure.restrict_congr_set (Ioi_ae_eq_Ici.symm.inter EventuallyEqSet.rfl),
        Set.Ioi_inter_Ioi, max_eq_left hu]
    rw [h1, lintegral_indicator measurableSet_Ici, hset,
      setLIntegral_Ioi_inv_sq (zero_lt_one.trans_le hu)]
  have hrhs : ∫⁻ t, (∫⁻ u, K u t ∂μf) ∂ν =
      ∫⁻ t, A (ENNReal.ofReal t) / ENNReal.ofReal (t ^ 2) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_ofReal_subAdjusterStieltjes_eq hA] with t heq
    have h2 : (fun u ↦ K u t) = (Set.Iic t).indicator fun _ ↦ (ENNReal.ofReal (t ^ 2))⁻¹ := by
      ext u; simp only [K, Set.indicator_apply, Set.mem_Iic]
    rw [h2, lintegral_indicator measurableSet_Iic, setLIntegral_const,
      measure_restrict_Ici_subAdjusterStieltjes_Iic hA t, heq, mul_comm, ← div_eq_mul_inv]
  exact hlhs.trans ((lintegral_lintegral_swap hK_meas.aemeasurable).trans hrhs)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Stieltjes–Tonelli calibration theorem (`ℝ≥0∞` integral form)**: under a probability measure
`P`, for any sub-adjuster `A` and any measurable `M : Ω → ℝ≥0∞` satisfying the reciprocal tail bound
`P {ω | ENNReal.ofReal u ≤ M ω} ≤ ENNReal.ofReal (1 / u)` for all `1 < u`, we have
`∫⁻ ω, adjustENNReal A (M ω) ∂P ≤ 1`. -/
theorem IsSubAdjuster.lintegral_adjustENNReal_le_one {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℝ≥0∞ → ℝ≥0∞} (hA : IsSubAdjuster A) {M : Ω → ℝ≥0∞} (hM : Measurable M)
    (hville : ∀ u : ℝ, 1 < u → P {ω | ENNReal.ofReal u ≤ M ω} ≤ ENNReal.ofReal (1 / u)) :
    ∫⁻ ω, adjustENNReal A (M ω) ∂P ≤ 1 := by
  -- Step 1: Deduce `P`-almost-everywhere finiteness of `M` from the reciprocal tail bound.
  have hae_fin : ∀ᵐ ω ∂P, M ω < ⊤ := by
    rw [ae_iff, ← nonpos_iff_eq_zero]
    have hle_n (n : ℕ) : P {ω | ¬ M ω < ⊤} ≤ ENNReal.ofReal (1 / ((n : ℝ) + 2)) := by
      refine (measure_mono fun ω hω ↦ ?_).trans (hville ((n : ℝ) + 2) (by linarith))
      rw [mem_ofPred_eq, not_lt, top_le_iff] at hω
      simp only [mem_ofPred_eq, hω, le_top]
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      have h1 := (tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (h1.congr fun _ ↦ by push_cast; ring)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hle_n
  -- Step 2: Set up the Stieltjes measure `μf` on `[1, ∞)` and the Tonelli kernel `1_{u ≤ X(ω)}`.
  let μf : Measure ℝ := (subAdjusterStieltjes hA).measure.restrict (Set.Ici 1)
  let X : Ω → ℝ := fun ω ↦ (max 1 (M ω)).toReal
  have hX_meas : Measurable X := (measurable_const.max hM).ennreal_toReal
  let K : Ω → ℝ → ℝ≥0∞ := fun ω u ↦ if u ≤ X ω then 1 else 0
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_le measurable_snd (hX_meas.comp measurable_fst))
      measurable_const measurable_const
  -- Step 3: Majorize `adjustENNReal A (M ω)` a.e. by the `μf`-integral of `K ω`.
  have hdom : ∀ᵐ ω ∂P, adjustENNReal A (M ω) ≤ ∫⁻ u, K ω u ∂μf := by
    filter_upwards [hae_fin] with ω hMω
    have hmax_ne_top : max 1 (M ω) ≠ ⊤ := (max_lt ENNReal.one_lt_top hMω).ne
    have h1X : 1 ≤ X ω := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hmax_ne_top (le_max_left 1 (M ω))
    have hadj_eq : adjustENNReal A (M ω) = ENNReal.ofReal (subAdjusterBase A (X ω)) := by
      rw [subAdjusterBase, ite_eq_right (not_lt.mpr h1X),
        ENNReal.ofReal_toReal (hA.apply_ofReal_lt_top h1X).ne, ENNReal.ofReal_toReal hmax_ne_top,
        adjustENNReal]
    have hK_int : ∫⁻ u, K ω u ∂μf = μf (Set.Iic (X ω)) := by
      have hind : (fun u ↦ K ω u) = (Set.Iic (X ω)).indicator fun _ ↦ (1 : ℝ≥0∞) := by
        ext u; simp only [K, Set.indicator_apply, Set.mem_Iic]
      rw [hind, lintegral_indicator measurableSet_Iic, setLIntegral_const, one_mul]
    rw [hadj_eq, hK_int, measure_restrict_Ici_subAdjusterStieltjes_Iic hA (X ω)]
    exact ENNReal.ofReal_le_ofReal (subAdjusterBase_le_stieltjes hA (X ω))
  -- Step 4: Bound the `P`-marginal of `K` by `1 / u` and finish via Tonelli's theorem.
  have htail : ∀ᵐ u ∂μf, ∫⁻ ω, K ω u ∂P ≤ ENNReal.ofReal (1 / u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u (hu : 1 ≤ u)
    have hind : (fun ω ↦ K ω u) = {ω | u ≤ X ω}.indicator fun _ ↦ (1 : ℝ≥0∞) := by
      ext ω; simp only [K, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [hind, lintegral_indicator (measurableSet_le measurable_const hX_meas),
      setLIntegral_const, one_mul]
    rcases hu.eq_or_lt with rfl | hu_gt
    · simpa using prob_le_one
    · refine (measure_mono fun ω hω ↦ ?_).trans (hville u hu_gt)
      rw [mem_ofPred_eq] at hω ⊢
      have hne_top : max 1 (M ω) ≠ ⊤ := fun htop ↦ by
        have h0 : X ω = 0 := by simp only [X, htop, ENNReal.toReal_top]
        linarith
      have hle_max : ENNReal.ofReal u ≤ max 1 (M ω) :=
        ENNReal.ofReal_toReal hne_top ▸ ENNReal.ofReal_le_ofReal hω
      have hgt1 : (1 : ℝ≥0∞) < ENNReal.ofReal u := by
        simpa only [ENNReal.ofReal_one] using
          (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hu_gt)).mpr hu_gt
      exact (le_max_iff.mp hle_max).resolve_left hgt1.not_ge
  calc ∫⁻ ω, adjustENNReal A (M ω) ∂P
      ≤ ∫⁻ ω, (∫⁻ u, K ω u ∂μf) ∂P := lintegral_mono_ae hdom
    _ = ∫⁻ u, (∫⁻ ω, K ω u ∂P) ∂μf := lintegral_lintegral_swap hK_meas.aemeasurable
    _ ≤ ∫⁻ u, ENNReal.ofReal (1 / u) ∂μf := lintegral_mono_ae htail
    _ = ∫⁻ t in Set.Ioi (1 : ℝ), A (ENNReal.ofReal t) / ENNReal.ofReal (t ^ 2) :=
        lintegral_inv_subAdjusterStieltjes hA
    _ ≤ 1 := hA.lintegral_le_one

/-- **Stieltjes–Tonelli calibration theorem (e-variable form)**: under a probability measure `P`,
for any sub-adjuster `A` and any measurable `M : Ω → ℝ≥0∞` satisfying
`P {ω | ENNReal.ofReal u ≤ M ω} ≤ ENNReal.ofReal (1 / u)` for all `1 < u`,
`fun ω ↦ (adjustENNReal A (M ω)).toReal` is an e-variable under `P`. -/
theorem IsSubAdjuster.isEVariable_toReal_adjustENNReal {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℝ≥0∞ → ℝ≥0∞} (hA : IsSubAdjuster A) {M : Ω → ℝ≥0∞} (hM : Measurable M)
    (hville : ∀ u : ℝ, 1 < u → P {ω | ENNReal.ofReal u ≤ M ω} ≤ ENNReal.ofReal (1 / u)) :
    IsEVariable (fun ω ↦ (adjustENNReal A (M ω)).toReal) P := by
  have hY : Measurable fun ω ↦ adjustENNReal A (M ω) :=
    (measurable_adjustENNReal hA.monotoneOn).comp hM
  have hlint := hA.lintegral_adjustENNReal_le_one hM hville
  have hne_top : ∫⁻ ω, adjustENNReal A (M ω) ∂P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hlint
  refine ⟨integrable_toReal_of_lintegral_ne_top hY.aemeasurable hne_top,
    Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  rw [integral_toReal hY.aemeasurable (ae_lt_top hY hne_top)]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hlint).trans_eq ENNReal.toReal_one

/-- Admissible-adjuster specialization of `IsSubAdjuster.lintegral_adjustENNReal_le_one`. -/
theorem IsAdmissibleAdjuster.lintegral_adjustENNReal_le_one {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℝ≥0∞ → ℝ≥0∞} (hA : IsAdmissibleAdjuster A) {M : Ω → ℝ≥0∞} (hM : Measurable M)
    (hville : ∀ u : ℝ, 1 < u → P {ω | ENNReal.ofReal u ≤ M ω} ≤ ENNReal.ofReal (1 / u)) :
    ∫⁻ ω, adjustENNReal A (M ω) ∂P ≤ 1 :=
  hA.isSubAdjuster.lintegral_adjustENNReal_le_one hM hville

/-- Admissible-adjuster specialization of `IsSubAdjuster.isEVariable_toReal_adjustENNReal`. -/
theorem IsAdmissibleAdjuster.isEVariable_toReal_adjustENNReal {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℝ≥0∞ → ℝ≥0∞} (hA : IsAdmissibleAdjuster A) {M : Ω → ℝ≥0∞}
    (hM : Measurable M)
    (hville : ∀ u : ℝ, 1 < u → P {ω | ENNReal.ofReal u ≤ M ω} ≤ ENNReal.ofReal (1 / u)) :
    IsEVariable (fun ω ↦ (adjustENNReal A (M ω)).toReal) P :=
  hA.isSubAdjuster.isEVariable_toReal_adjustENNReal hM hville

section EProcessAdjustment
variable {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Ω → ℝ}

/-- For any sub-adjuster `A` and e-process `E` under a probability measure `P`, the adjusted
infinite-horizon supremum satisfies `∫⁻ ω, adjustENNReal A (eProcessSup E ω) ∂P ≤ 1`. -/
theorem IsSubAdjuster.lintegral_adjustENNReal_eProcessSup_le_one {A : ℝ≥0∞ → ℝ≥0∞}
    (hA : IsSubAdjuster A) (hE : IsEProcess E ℱ P) :
    ∫⁻ ω, adjustENNReal A (eProcessSup E ω) ∂P ≤ 1 :=
  hA.lintegral_adjustENNReal_le_one (measurable_eProcessSup hE.stronglyAdapted)
    fun _ hu ↦ IsEProcess.measure_le_eProcessSup_le hE (zero_lt_one.trans hu)

/-- For any sub-adjuster `A` and e-process `E` under a probability measure `P`,
`fun ω ↦ (adjustENNReal A (eProcessSup E ω)).toReal` is an e-variable under `P`. -/
theorem IsSubAdjuster.isEVariable_toReal_adjustENNReal_eProcessSup {A : ℝ≥0∞ → ℝ≥0∞}
    (hA : IsSubAdjuster A) (hE : IsEProcess E ℱ P) :
    IsEVariable (fun ω ↦ (adjustENNReal A (eProcessSup E ω)).toReal) P :=
  hA.isEVariable_toReal_adjustENNReal (measurable_eProcessSup hE.stronglyAdapted)
    fun _ hu ↦ IsEProcess.measure_le_eProcessSup_le hE (zero_lt_one.trans hu)

/-- **Adjusted running maxima of e-processes are e-processes**: for any sub-adjuster `A` and any
e-process `E` under a probability measure `P`, `(t, ω) ↦ adjustReal A (runningMaxProcess E t ω)` is
an e-process on `(Ω, ℱ, P)`. -/
theorem IsSubAdjuster.isEProcess_adjustReal_runningMaxProcess {A : ℝ≥0∞ → ℝ≥0∞}
    (hA : IsSubAdjuster A) (hE : IsEProcess E ℱ P) :
    IsEProcess (fun t ω ↦ adjustReal A (runningMaxProcess E t ω)) ℱ P := by
  let Z : ℕ → Ω → ℝ := fun t ω ↦ adjustReal A (runningMaxProcess E t ω)
  have hadp : StronglyAdapted ℱ Z :=
    stronglyAdapted_adjustReal hA.monotoneOn (stronglyAdapted_runningMaxProcess hE.stronglyAdapted)
  refine ⟨hadp, fun _ ↦ Eventually.of_forall fun _ ↦ adjustReal_nonneg _ _, fun τ hτ ↦ ?_⟩
  have hm : Measurable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue Z τ)) :=
    (measurable_stoppedValue_of_countable
      (fun n ↦ (hadp n).measurable.mono (ℱ.le n) le_rfl) hτ.measurable').indicator
      hτ.measurableSet_eq_top.compl
  refine (hA.isEVariable_toReal_adjustENNReal_eProcessSup hE).mono
    hm.stronglyMeasurable.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦
      Set.indicator_nonneg (fun _ _ ↦ by simp only [stoppedValue, adjustReal_nonneg]) ω) ?_
  filter_upwards [IsEProcess.ae_eProcessSup_lt_top hE] with ω hsup
  by_cases htop : τ ω = ⊤
  · simp only [Set.mem_ofPred_eq, ne_eq, htop, not_true_eq_false, not_false_eq_true,
      Set.indicator_of_notMem, ENNReal.toReal_nonneg]
  · rw [Set.indicator_of_mem (show ω ∈ {x | τ x ≠ ⊤} from htop)]
    lift τ ω to ℕ using htop with k hk
    rw [stoppedValue_of_eq hk.symm]
    have hmax_ne_top : max 1 (eProcessSup E ω) ≠ ⊤ := (max_lt ENNReal.one_lt_top hsup).ne
    have h1_le : 1 ≤ (max 1 (eProcessSup E ω)).toReal := by
      simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono hmax_ne_top (le_max_left 1 (eProcessSup E ω))
    have hadj_ne_top : adjustENNReal A (eProcessSup E ω) ≠ ⊤ := by
      rw [adjustENNReal, ← ENNReal.ofReal_toReal hmax_ne_top]
      exact (hA.apply_ofReal_lt_top h1_le).ne
    exact ENNReal.toReal_mono hadj_ne_top
      (adjustENNReal_mono hA.monotoneOn (ofReal_runningMaxProcess_le_eProcessSup E k ω))

/-- When `1 ≤ E 0 ω` everywhere, clamping at `1` is redundant and
`(t, ω) ↦ (A (ENNReal.ofReal (runningMaxProcess E t ω))).toReal` is directly an e-process. -/
theorem IsSubAdjuster.isEProcess_toReal_apply_runningMaxProcess {A : ℝ≥0∞ → ℝ≥0∞}
    (hA : IsSubAdjuster A) (hE : IsEProcess E ℱ P) (hE0 : ∀ ω, 1 ≤ E 0 ω) :
    IsEProcess (fun t ω ↦ (A (ENNReal.ofReal (runningMaxProcess E t ω))).toReal) ℱ P := by
  have heq : (fun t ω ↦ (A (ENNReal.ofReal (runningMaxProcess E t ω))).toReal) =
      fun t ω ↦ adjustReal A (runningMaxProcess E t ω) := by
    ext t ω
    exact (adjustReal_of_one_le A ((hE0 ω).trans (le_runningMaxProcess E (Nat.zero_le t) ω))).symm
  exact heq ▸ hA.isEProcess_adjustReal_runningMaxProcess hE

/-- Admissible-adjuster specialization of
`IsSubAdjuster.lintegral_adjustENNReal_eProcessSup_le_one`. -/
theorem IsAdmissibleAdjuster.lintegral_adjustENNReal_eProcessSup_le_one {A : ℝ≥0∞ → ℝ≥0∞}
    (hA : IsAdmissibleAdjuster A) (hE : IsEProcess E ℱ P) :
    ∫⁻ ω, adjustENNReal A (eProcessSup E ω) ∂P ≤ 1 :=
  hA.isSubAdjuster.lintegral_adjustENNReal_eProcessSup_le_one hE

/-- Admissible-adjuster specialization of
`IsSubAdjuster.isEVariable_toReal_adjustENNReal_eProcessSup`. -/
theorem IsAdmissibleAdjuster.isEVariable_toReal_adjustENNReal_eProcessSup {A : ℝ≥0∞ → ℝ≥0∞}
    (hA : IsAdmissibleAdjuster A) (hE : IsEProcess E ℱ P) :
    IsEVariable (fun ω ↦ (adjustENNReal A (eProcessSup E ω)).toReal) P :=
  hA.isSubAdjuster.isEVariable_toReal_adjustENNReal_eProcessSup hE

/-- Admissible-adjuster specialization of `IsSubAdjuster.isEProcess_adjustReal_runningMaxProcess`.
-/
theorem IsAdmissibleAdjuster.isEProcess_adjustReal_runningMaxProcess {A : ℝ≥0∞ → ℝ≥0∞}
    (hA : IsAdmissibleAdjuster A) (hE : IsEProcess E ℱ P) :
    IsEProcess (fun t ω ↦ adjustReal A (runningMaxProcess E t ω)) ℱ P :=
  hA.isSubAdjuster.isEProcess_adjustReal_runningMaxProcess hE

/-- Admissible-adjuster specialization of
`IsSubAdjuster.isEProcess_toReal_apply_runningMaxProcess`. -/
theorem IsAdmissibleAdjuster.isEProcess_toReal_apply_runningMaxProcess {A : ℝ≥0∞ → ℝ≥0∞}
    (hA : IsAdmissibleAdjuster A) (hE : IsEProcess E ℱ P) (hE0 : ∀ ω, 1 ≤ E 0 ω) :
    IsEProcess (fun t ω ↦ (A (ENNReal.ofReal (runningMaxProcess E t ω))).toReal) ℱ P :=
  hA.isSubAdjuster.isEProcess_toReal_apply_runningMaxProcess hE hE0

end EProcessAdjustment

private lemma eq_of_isAdmissibleAdjuster_of_le {A B : ℝ≥0∞ → ℝ≥0∞} (hAdm : IsAdmissibleAdjuster A)
    (hB : IsSubAdjuster B) (hBtop : B ⊤ = ⊤) (hAB : ∀ x ∈ Set.Ici 1, A x ≤ B x) :
    ∀ x ∈ Set.Ici 1, A x = B x := fun x hx ↦ by
  have hA : IsSubAdjuster A := hAdm.isSubAdjuster
  by_cases hxtop : x = ⊤
  · rw [hxtop, hAdm.apply_top, hBtop]
  · refine le_antisymm (hAB x hx) ?_
    by_contra hnot_le
    -- Step 1: Extract a finite gap `2δ > 0` at `u₀ = x.toReal` and a right neighborhood `J`.
    have hlt : A x < B x := lt_of_le_of_ne (hAB x hx) (fun heq ↦ hnot_le heq.symm.le)
    let u₀ : ℝ := x.toReal
    have hu₀ : 1 ≤ u₀ := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hxtop hx
    rw [← ENNReal.ofReal_toReal hxtop] at hlt
    have hA_fin : A (ENNReal.ofReal u₀) ≠ ⊤ := (hA.apply_ofReal_lt_top hu₀).ne
    have hB_fin : B (ENNReal.ofReal u₀) ≠ ⊤ := (hB.apply_ofReal_lt_top hu₀).ne
    have hlt_real : (A (ENNReal.ofReal u₀)).toReal < (B (ENNReal.ofReal u₀)).toReal :=
      (ENNReal.toReal_lt_toReal hA_fin hB_fin).mpr hlt
    let δ : ℝ := ((B (ENNReal.ofReal u₀)).toReal - (A (ENNReal.ofReal u₀)).toReal) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hcont_real : ContinuousWithinAt (fun v : ℝ ↦ (A (ENNReal.ofReal v)).toReal)
        (Set.Ici u₀) u₀ :=
      (ENNReal.continuousAt_toReal hA_fin).tendsto.comp (hAdm.continuousWithinAt hu₀)
    have hev : {v : ℝ | (A (ENNReal.ofReal v)).toReal < (A (ENNReal.ofReal u₀)).toReal + δ} ∈
        𝓝[≥] u₀ := hcont_real.eventually (Iio_mem_nhds (by linarith))
    rw [Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨r, hr_pos, hr_sub⟩ := hev
    let u₁ : ℝ := u₀ + r
    have hu₀₁ : u₀ < u₁ := by dsimp [u₁]; linarith
    have hu₁_pos : 0 < u₁ := (zero_lt_one.trans_le hu₀).trans hu₀₁
    let J : Set ℝ := Set.Ioo u₀ u₁
    have hJ_inter : J ∩ Set.Ioi 1 = J := inter_eq_self_of_subset_left fun _ hv ↦ hu₀.trans_lt hv.1
    -- Step 2: Establish a uniform positive integrand gap `c` on `J = (u₀, u₁)`.
    let c : ℝ≥0∞ := ENNReal.ofReal (δ / u₁ ^ 2)
    have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (div_pos hδ_pos (sq_pos_of_pos hu₁_pos))
    have hgap : ∀ v ∈ J, A (ENNReal.ofReal v) / ENNReal.ofReal (v ^ 2) + c ≤
        B (ENNReal.ofReal v) / ENNReal.ofReal (v ^ 2) := fun v hv ↦ by
      have hv1 : 1 ≤ v := hu₀.trans hv.1.le
      have hv_pos : 0 < v := zero_lt_one.trans_le hv1
      have hv_mem : v ∈ Metric.ball u₀ r ∩ Set.Ici u₀ := by
        refine ⟨?_, hv.1.le⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hv.1.le)]
        have hv2 : v < u₀ + r := hv.2; linarith
      have hAv_lt : (A (ENNReal.ofReal v)).toReal < (A (ENNReal.ofReal u₀)).toReal + δ :=
        hr_sub hv_mem
      have hBv_ge : (B (ENNReal.ofReal u₀)).toReal ≤ (B (ENNReal.ofReal v)).toReal :=
        ENNReal.toReal_mono (hB.apply_ofReal_lt_top hv1).ne
          (hB.monotoneOn (ENNReal.one_le_ofReal.mpr hu₀) (ENNReal.one_le_ofReal.mpr hv1)
            (ENNReal.ofReal_le_ofReal hv.1.le))
      have hsum_le : (A (ENNReal.ofReal v)).toReal + δ ≤ (B (ENNReal.ofReal v)).toReal := by
        have hδ_eq : δ =
          ((B (ENNReal.ofReal u₀)).toReal - (A (ENNReal.ofReal u₀)).toReal) / 2 := rfl
        linarith
      have hc_le : c ≤ ENNReal.ofReal (δ / v ^ 2) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hδ_pos.le (sq_pos_of_pos hv_pos)
          (pow_le_pow_left₀ hv_pos.le hv.2.le 2))
      have hv2_pos : 0 < v ^ 2 := sq_pos_of_pos hv_pos
      calc A (ENNReal.ofReal v) / ENNReal.ofReal (v ^ 2) + c
          ≤ ENNReal.ofReal ((A (ENNReal.ofReal v)).toReal / v ^ 2) +
              ENNReal.ofReal (δ / v ^ 2) := by
            rw [ENNReal.ofReal_div_of_pos hv2_pos,
              ENNReal.ofReal_toReal (hA.apply_ofReal_lt_top hv1).ne]; gcongr
        _ = ENNReal.ofReal (((A (ENNReal.ofReal v)).toReal + δ) / v ^ 2) := by
            rw [← ENNReal.ofReal_add (div_nonneg ENNReal.toReal_nonneg hv2_pos.le)
              (div_nonneg hδ_pos.le hv2_pos.le), add_div]
        _ ≤ ENNReal.ofReal ((B (ENNReal.ofReal v)).toReal / v ^ 2) :=
            ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hsum_le hv2_pos.le)
        _ = B (ENNReal.ofReal v) / ENNReal.ofReal (v ^ 2) := by
            rw [ENNReal.ofReal_div_of_pos hv2_pos,
              ENNReal.ofReal_toReal (hB.apply_ofReal_lt_top hv1).ne]
    -- Step 3: Split the calibration integral over `J` and `Jᶜ` to contradict `∫⁻ fB ≤ 1`.
    let fA : ℝ → ℝ≥0∞ := fun v ↦ A (ENNReal.ofReal v) / ENNReal.ofReal (v ^ 2)
    let fB : ℝ → ℝ≥0∞ := fun v ↦ B (ENNReal.ofReal v) / ENNReal.ofReal (v ^ 2)
    let ν : Measure ℝ := volume.restrict (Set.Ioi 1)
    have hνJ_pos : 0 < ν J := by
      rw [Measure.restrict_apply measurableSet_Ioo, hJ_inter, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hu₀₁)
    have hη_pos : 0 < c * ν J := ENNReal.mul_pos hc_pos.ne' hνJ_pos.ne'
    have hJ_le : (∫⁻ v in J, fA v ∂ν) + c * ν J ≤ ∫⁻ v in J, fB v ∂ν := by
      have hadd : (∫⁻ v in J, fA v ∂ν) + c * ν J = ∫⁻ v in J, (fA v + c) ∂ν := by
        rw [← setLIntegral_const J c, ← lintegral_add_right' _ aemeasurable_const]
      exact hadd ▸ setLIntegral_mono' measurableSet_Ioo fun v hv ↦ hgap v hv
    have hJc_le : ∫⁻ v in Jᶜ, fA v ∂ν ≤ ∫⁻ v in Jᶜ, fB v ∂ν := by
      rw [Measure.restrict_restrict measurableSet_Ioo.compl]
      exact setLIntegral_mono' (measurableSet_Ioo.compl.inter measurableSet_Ioi) fun v hv ↦
        ENNReal.div_le_div_right (hAB _ (ENNReal.one_le_ofReal.mpr hv.2.out.le)) _
    have htot : (1 : ℝ≥0∞) + c * ν J ≤ 1 :=
      calc (1 : ℝ≥0∞) + c * ν J
          = ((∫⁻ v in J, fA v ∂ν) + ∫⁻ v in Jᶜ, fA v ∂ν) + c * ν J := by
            rw [lintegral_add_compl _ measurableSet_Ioo, hAdm.lintegral_eq_one]
        _ = ((∫⁻ v in J, fA v ∂ν) + c * ν J) + ∫⁻ v in Jᶜ, fA v ∂ν := by ac_rfl
        _ ≤ (∫⁻ v in J, fB v ∂ν) + ∫⁻ v in Jᶜ, fB v ∂ν := add_le_add hJ_le hJc_le
        _ = ∫⁻ v, fB v ∂ν := lintegral_add_compl _ measurableSet_Ioo
        _ ≤ 1 := hB.lintegral_le_one
    exact (ENNReal.lt_add_right ENNReal.one_ne_top hη_pos.ne').not_ge htot

/-- **Choe–Ramdas maximality characterization of admissible adjusters**: for any sub-adjuster `A`
diverging to `⊤` as `u → ∞` with `A ⊤ = ⊤`, `IsAdmissibleAdjuster A` holds if and only if `A` is
pointwise maximal on `Set.Ici 1` among all sub-adjusters `B` diverging to `⊤` with `B ⊤ = ⊤`. -/
theorem isAdmissibleAdjuster_iff_maximal {A : ℝ≥0∞ → ℝ≥0∞} (hA : IsSubAdjuster A)
    (htend : Tendsto (fun u : ℝ ↦ A (ENNReal.ofReal u)) atTop (𝓝 ⊤)) (htop : A ⊤ = ⊤) :
    IsAdmissibleAdjuster A ↔
      ∀ B : ℝ≥0∞ → ℝ≥0∞, IsSubAdjuster B →
        Tendsto (fun u : ℝ ↦ B (ENNReal.ofReal u)) atTop (𝓝 ⊤) → B ⊤ = ⊤ →
        (∀ x ∈ Set.Ici 1, A x ≤ B x) → ∀ x ∈ Set.Ici 1, A x = B x := by
  refine ⟨fun hAdm B hB _ hBtop hAB ↦ eq_of_isAdmissibleAdjuster_of_le hAdm hB hBtop hAB,
    fun hmax ↦ ?_⟩
  have haemeas_div : AEMeasurable (fun v : ℝ ↦ A (ENNReal.ofReal v) / ENNReal.ofReal (v ^ 2))
      (volume.restrict (Set.Ioi 1)) := by
    have hm : Measurable fun v : ℝ ↦ adjustENNReal A (ENNReal.ofReal v) / ENNReal.ofReal (v ^ 2) :=
      ((measurable_adjustENNReal hA.monotoneOn).comp ENNReal.measurable_ofReal).div
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2))
    refine hm.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [adjustENNReal_of_one_le A (ENNReal.one_le_ofReal.mpr hv.out.le)]
  -- Step 1: Deduce right-continuity by comparing `A` against its Stieltjes regularization `B₁`.
  have hrcont : ∀ u : ℝ, 1 ≤ u →
      ContinuousWithinAt (fun v : ℝ ↦ A (ENNReal.ofReal v)) (Set.Ici u) u := by
    let B₁ : ℝ≥0∞ → ℝ≥0∞ := fun x ↦
      if x = ⊤ then ⊤ else if x < 1 then A x else ENNReal.ofReal (subAdjusterStieltjes hA x.toReal)
    have hB₁_ofReal {v : ℝ} (hv : 1 ≤ v) :
        B₁ (ENNReal.ofReal v) = ENNReal.ofReal (subAdjusterStieltjes hA v) := by
      have hnot_lt : ¬ ENNReal.ofReal v < 1 := not_lt.mpr (ENNReal.one_le_ofReal.mpr hv)
      simp only [B₁, ENNReal.ofReal_ne_top, ↓reduceIte, hnot_lt,
        ENNReal.toReal_ofReal (zero_le_one.trans hv)]
    have hB₁_mono : MonotoneOn B₁ (Set.Ici 1) := fun x hx y hy hxy ↦ by
      by_cases hytop : y = ⊤
      · simp only [B₁, hytop, ↓reduceIte, le_top]
      · have hxtop : x ≠ ⊤ := ne_top_of_le_ne_top hytop hxy
        simp only [B₁, hxtop, hytop, ↓reduceIte]
        rw [ite_eq_right (not_lt.mpr hx.out), ite_eq_right (not_lt.mpr hy.out)]
        exact ENNReal.ofReal_le_ofReal
          ((subAdjusterStieltjes hA).mono (ENNReal.toReal_mono hytop hxy))
    have hB₁_lint :
        ∫⁻ v in Set.Ioi (1 : ℝ), B₁ (ENNReal.ofReal v) / ENNReal.ofReal (v ^ 2) ≤ 1 := by
      refine (lintegral_congr_ae ?_).trans_le hA.lintegral_le_one
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_ofReal_subAdjusterStieltjes_eq hA]
        with v hv heq
      rw [hB₁_ofReal hv.out.le, heq]
    have hAB₁ : ∀ x ∈ Set.Ici 1, A x ≤ B₁ x := fun x hx ↦ by
      by_cases hxtop : x = ⊤
      · simp only [B₁, hxtop, ↓reduceIte, htop, le_refl]
      · have hu : 1 ≤ x.toReal := by
          simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hxtop hx
        rw [← ENNReal.ofReal_toReal hxtop, hB₁_ofReal hu]
        have hbase : A (ENNReal.ofReal x.toReal) = ENNReal.ofReal (subAdjusterBase A x.toReal) := by
          rw [subAdjusterBase, ite_eq_right (not_lt.mpr hu),
            ENNReal.ofReal_toReal (hA.apply_ofReal_lt_top hu).ne]
        exact hbase ▸ ENNReal.ofReal_le_ofReal (subAdjusterBase_le_stieltjes hA x.toReal)
    have hB₁_tend : Tendsto (fun v : ℝ ↦ B₁ (ENNReal.ofReal v)) atTop (𝓝 ⊤) := by
      refine tendsto_nhds_top_mono htend ?_
      filter_upwards [eventually_ge_atTop 1] with v hv using hAB₁ _ (ENNReal.one_le_ofReal.mpr hv)
    have heq := hmax B₁ ⟨hB₁_mono, hB₁_lint⟩ hB₁_tend (by simp only [B₁, ↓reduceIte]) hAB₁
    intro u hu
    have hst_cont : ContinuousWithinAt
        (fun v : ℝ ↦ ENNReal.ofReal (subAdjusterStieltjes hA v)) (Set.Ici u) u :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((subAdjusterStieltjes hA).right_continuous u)
    have hcongr (v : ℝ) (hv : v ∈ Set.Ici u) :
        A (ENNReal.ofReal v) = ENNReal.ofReal (subAdjusterStieltjes hA v) :=
      (heq _ (ENNReal.one_le_ofReal.mpr (hu.trans hv))).trans (hB₁_ofReal (hu.trans hv))
    exact hst_cont.congr hcongr (hcongr u le_rfl)
  -- Step 2: Deduce exact unit calibration by comparing `A` against `B₂ := A + (1 - I_A)`.
  have hlint_eq : ∫⁻ v in Set.Ioi (1 : ℝ), A (ENNReal.ofReal v) / ENNReal.ofReal (v ^ 2) = 1 := by
    let IA : ℝ≥0∞ := ∫⁻ v in Set.Ioi (1 : ℝ), A (ENNReal.ofReal v) / ENNReal.ofReal (v ^ 2)
    let δ : ℝ≥0∞ := 1 - IA
    let B₂ : ℝ≥0∞ → ℝ≥0∞ := fun x ↦ A x + δ
    have hB₂_mono : MonotoneOn B₂ (Set.Ici 1) := fun _ hx _ hy hxy ↦ by
      dsimp [B₂]; gcongr; exact hA.monotoneOn hx hy hxy
    have hB₂_lint :
        ∫⁻ v in Set.Ioi (1 : ℝ), B₂ (ENNReal.ofReal v) / ENNReal.ofReal (v ^ 2) ≤ 1 := by
      have hcongr : EqOn (fun v : ℝ ↦ B₂ (ENNReal.ofReal v) / ENNReal.ofReal (v ^ 2))
          (fun v : ℝ ↦ A (ENNReal.ofReal v) / ENNReal.ofReal (v ^ 2) +
            δ * (ENNReal.ofReal (v ^ 2))⁻¹) (Set.Ioi 1) :=
        fun _ _ ↦ by simp only [B₂, div_eq_mul_inv, add_mul]
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_add_left' haemeas_div,
        lintegral_const_mul _ measurable_inv_ofReal_sq, setLIntegral_Ioi_inv_sq zero_lt_one,
        div_one, ENNReal.ofReal_one, mul_one]
      exact (add_tsub_cancel_of_le hA.lintegral_le_one).le
    have hAB₂ : ∀ x ∈ Set.Ici 1, A x ≤ B₂ x := fun _ _ ↦ le_self_add
    have hB₂_tend : Tendsto (fun v : ℝ ↦ B₂ (ENNReal.ofReal v)) atTop (𝓝 ⊤) :=
      tendsto_nhds_top_mono htend (Eventually.of_forall fun _ ↦ le_self_add)
    have heq1 := hmax B₂ ⟨hB₂_mono, hB₂_lint⟩ hB₂_tend
      (by simp only [B₂, htop, top_add]) hAB₂ 1 self_mem_Ici
    have hA1_ne_top : A 1 ≠ ⊤ := by
      simpa only [ENNReal.ofReal_one] using (hA.apply_ofReal_lt_top le_rfl).ne
    have hδ0 : δ = 0 :=
      (ENNReal.add_right_inj hA1_ne_top).mp (by simpa only [add_zero, B₂] using heq1.symm)
    exact le_antisymm hA.lintegral_le_one (tsub_eq_zero_iff_le.mp hδ0)
  exact ⟨hA.monotoneOn, hrcont, htend, htop, hlint_eq⟩

end StieltjesTonelliCalibration

/-! ### Concrete admissible adjusters: `sqrtAdjuster` ($A_2$) and `logAdjuster` ($A_1$) -/

section ConcreteAdjusters

/-- The square-root admissible adjuster `sqrtAdjuster x = ENNReal.ofReal (√x.toReal - 1)` on
`[1, ∞)` (clamped to `0` below `1` via `ENNReal.ofReal` and equal to `⊤` at `⊤`). -/
@[expose] noncomputable def sqrtAdjuster (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then ⊤ else ENNReal.ofReal (√x.toReal - 1)

/-- Definitional unfolding of `sqrtAdjuster`. -/
lemma sqrtAdjuster_def (x : ℝ≥0∞) :
    sqrtAdjuster x = if x = ⊤ then ⊤ else ENNReal.ofReal (√x.toReal - 1) := rfl

/-- Value of `sqrtAdjuster` at `⊤`. -/
@[simp, grind =] lemma sqrtAdjuster_top : sqrtAdjuster ⊤ = ⊤ := by
  simp only [sqrtAdjuster, ↓reduceIte]

/-- Value of `sqrtAdjuster` at `1`. -/
@[simp, grind =] lemma sqrtAdjuster_one : sqrtAdjuster 1 = 0 := by
  simp only [sqrtAdjuster, ENNReal.one_ne_top, ↓reduceIte, ENNReal.toReal_one, Real.sqrt_one,
    sub_self, ENNReal.ofReal_zero]

/-- Evaluation of `sqrtAdjuster` on finite inputs `ENNReal.ofReal u` with `1 ≤ u`. -/
lemma sqrtAdjuster_ofReal {u : ℝ} (hu : 1 ≤ u) :
    sqrtAdjuster (ENNReal.ofReal u) = ENNReal.ofReal (√u - 1) := by
  simp only [sqrtAdjuster, ENNReal.ofReal_ne_top, ↓reduceIte,
    ENNReal.toReal_ofReal (zero_le_one.trans hu)]

/-- **Admissibility of the square-root adjuster $A_2(u) = \sqrt{u} - 1$**. -/
theorem isAdmissibleAdjuster_sqrtAdjuster : IsAdmissibleAdjuster sqrtAdjuster := by
  refine ⟨?_, ?_, ?_, sqrtAdjuster_top, ?_⟩
  · intro x _ y _ hxy
    by_cases hy : y = ⊤
    · simp only [hy, sqrtAdjuster_top, le_top]
    · have hx : x ≠ ⊤ := ne_top_of_le_ne_top hy hxy
      simp only [sqrtAdjuster, hx, hy, ↓reduceIte]
      exact ENNReal.ofReal_le_ofReal
        (sub_le_sub_right (Real.sqrt_le_sqrt (ENNReal.toReal_mono hy hxy)) 1)
  · intro u hu
    have hcont : Continuous (fun v : ℝ ↦ ENNReal.ofReal (√v - 1)) :=
      ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.sub continuous_const)
    exact hcont.continuousWithinAt.congr
      (fun v hv ↦ sqrtAdjuster_ofReal (hu.trans hv)) (sqrtAdjuster_ofReal hu)
  · have hlim_real : Tendsto (fun u : ℝ ↦ √u - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1) Real.tendsto_sqrt_atTop
    refine (ENNReal.tendsto_ofReal_atTop.comp hlim_real).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with u hu using (sqrtAdjuster_ofReal hu).symm
  · let g : ℝ → ℝ := fun u ↦ -2 * (√u)⁻¹ + u⁻¹
    let g' : ℝ → ℝ := fun u ↦ (√u - 1) / u ^ 2
    have hg_cont : ContinuousWithinAt g (Set.Ici 1) 1 :=
      ((continuousAt_const.mul (Real.continuous_sqrt.continuousAt.inv₀ (by norm_num))).add
        (continuousAt_id.inv₀ one_ne_zero)).continuousWithinAt
    have hg_deriv : ∀ u ∈ Set.Ioi (1 : ℝ), HasDerivAt g (g' u) u := fun u hu ↦ by
      have hu0 : 0 < u := zero_lt_one.trans hu
      have hsq_pos : 0 < √u := Real.sqrt_pos.mpr hu0
      convert (((Real.hasDerivAt_sqrt hu0.ne').inv hsq_pos.ne').const_mul (-2)).add
        (hasDerivAt_inv hu0.ne') using 1
      dsimp [g']; field_simp [hu0.ne', hsq_pos.ne']
      have h4 : √u ^ 4 = u ^ 2 := by
        calc √u ^ 4 = (√u ^ 2) ^ 2 := by ring
          _ = u ^ 2 := by rw [Real.sq_sqrt hu0.le]
      linarith [show √u ^ 3 * (√u - 1) = √u ^ 4 - √u ^ 3 by ring, h4]
    have hg'_nn : ∀ u ∈ Set.Ioi (1 : ℝ), 0 ≤ g' u := fun u hu ↦
      div_nonneg (sub_nonneg.mpr (Real.one_le_sqrt.mpr hu.out.le)) (sq_nonneg u)
    have hg_top : Tendsto g atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ -2 * (√u)⁻¹) atTop (𝓝 (-2 * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
      have h2 := h1.add tendsto_inv_atTop_zero
      rw [show (-2 : ℝ) * 0 + 0 = 0 by norm_num] at h2; exact h2
    have hint_g' := integrableOn_Ioi_deriv_of_nonneg hg_cont hg_deriv hg'_nn hg_top
    have hval_g' : ∫ u in Set.Ioi (1 : ℝ), g' u = 1 := by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg hg_cont hg_deriv hg'_nn hg_top]
      simp only [g, Real.sqrt_one, inv_one, mul_one]
      norm_num
    have hcongr : EqOn (fun u : ℝ ↦ sqrtAdjuster (ENNReal.ofReal u) / ENNReal.ofReal (u ^ 2))
        (fun u : ℝ ↦ ENNReal.ofReal (g' u)) (Set.Ioi 1) := fun u hu ↦ by
      dsimp only [g']
      rw [sqrtAdjuster_ofReal hu.out.le,
        ← ENNReal.ofReal_div_of_pos (sq_pos_of_pos (zero_lt_one.trans hu))]
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))] g' := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hg'_nn u hu
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint_g' hnn_ae, hval_g', ENNReal.ofReal_one]

/-- The logarithmic admissible adjuster
`logAdjuster x = ENNReal.ofReal ((x.toReal - 1 - Real.log x.toReal) / (Real.log x.toReal) ^ 2)` on
`(1, ∞)`, extended continuously by `1 / 2` on `[0, 1]` and `⊤` at `⊤`. -/
@[expose] noncomputable def logAdjuster (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then ⊤
  else if x ≤ 1 then ENNReal.ofReal (1 / 2)
  else ENNReal.ofReal ((x.toReal - 1 - Real.log x.toReal) / (Real.log x.toReal) ^ 2)

/-- Definitional unfolding of `logAdjuster`. -/
lemma logAdjuster_def (x : ℝ≥0∞) : logAdjuster x =
    if x = ⊤ then ⊤ else if x ≤ 1 then ENNReal.ofReal (1 / 2)
    else ENNReal.ofReal ((x.toReal - 1 - Real.log x.toReal) / (Real.log x.toReal) ^ 2) := rfl

/-- Value of `logAdjuster` at `⊤`. -/
@[simp, grind =] lemma logAdjuster_top : logAdjuster ⊤ = ⊤ := by simp only [logAdjuster, ↓reduceIte]

/-- Value of `logAdjuster` at `1`. -/
@[simp, grind =] lemma logAdjuster_one : logAdjuster 1 = ENNReal.ofReal (1 / 2) := by
  simp only [logAdjuster, ENNReal.one_ne_top, ↓reduceIte, le_refl]

/-- Evaluation of `logAdjuster` on finite inputs `ENNReal.ofReal u` with `1 < u`. -/
lemma logAdjuster_ofReal_of_gt_one {u : ℝ} (hu : 1 < u) :
    logAdjuster (ENNReal.ofReal u) =
      ENNReal.ofReal ((u - 1 - Real.log u) / (Real.log u) ^ 2) := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hgt1 : ¬ ENNReal.ofReal u ≤ 1 :=
    not_le.mpr (ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff hu0).mpr hu)
  simp only [logAdjuster, ENNReal.ofReal_ne_top, ↓reduceIte, hgt1, ENNReal.toReal_ofReal hu0.le]

private noncomputable def expQuadAux (t : ℝ) : ℝ :=
  if t ≤ 0 then 1 / 2 else (Real.exp t - 1 - t) / t ^ 2

private lemma eventually_expQuadAux_eq_𝓝 {t : ℝ} (ht : 0 < t) :
    expQuadAux =ᶠ[𝓝 t] fun s : ℝ ↦ (Real.exp s - 1 - s) / s ^ 2 := by
  filter_upwards [Ioi_mem_nhds ht] with s hs
  simp only [expQuadAux, ite_eq_right (not_le.mpr hs.out)]

private lemma half_le_expQuadAux {t : ℝ} (ht : 0 ≤ t) : 1 / 2 ≤ expQuadAux t := by
  simp only [expQuadAux]; split_ifs with h0
  · exact le_rfl
  · push Not at h0; rw [le_div_iff₀ (sq_pos_of_pos h0)]
    linarith [Real.quadratic_le_exp_of_nonneg ht]

private lemma continuousOn_expQuadAux_Ici : ContinuousOn expQuadAux (Set.Ici 0) := by
  intro t ht
  rcases ht.out.eq_or_lt with rfl | ht_pos
  · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, expQuadAux, ite_eq_left le_rfl]
    have hup : Tendsto (fun s : ℝ ↦ 1 / 2 + 2 / 9 * s) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      have h0 : Tendsto (fun s : ℝ ↦ 1 / 2 + 2 / 9 * s) (𝓝 0) (𝓝 (1 / 2 + 2 / 9 * 0)) :=
        Continuous.tendsto (by fun_prop) 0
      simpa only [mul_zero, add_zero] using h0.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs using half_le_expQuadAux hs.out.le
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
      rw [expQuadAux, ite_eq_right (not_le.mpr hs.1)]
      have hb := Real.exp_bound' hs.1.le hs.2 (n := 3) (by positivity)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
        Nat.factorial, Nat.cast_one, div_one, zero_add, pow_one] at hb
      rw [div_le_iff₀ (sq_pos_of_pos hs.1)]; nlinarith [sq_pos_of_pos hs.1]
  · have hcont : ContinuousAt (fun s : ℝ ↦ (Real.exp s - 1 - s) / s ^ 2) t :=
      ((Real.continuous_exp.continuousAt.sub continuousAt_const).sub continuousAt_id).div
        (continuousAt_id.pow 2) (pow_ne_zero 2 ht_pos.ne')
    exact (hcont.congr_of_eventuallyEq (eventually_expQuadAux_eq_𝓝 ht_pos)).continuousWithinAt

private lemma monotoneOn_expQuadAux_Ici : MonotoneOn expQuadAux (Set.Ici 0) := by
  let p₁ : ℝ → ℝ := fun t ↦ (t - 1) * Real.exp t + 1
  have hp₁_mono : MonotoneOn p₁ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt p₁ (t * Real.exp t) t := by
      convert (((hasDerivAt_id' t).sub_const 1).mul (Real.hasDerivAt_exp t)).add_const 1 using 1
      ring
    rw [hd.deriv]; exact mul_nonneg ht.out.le (Real.exp_nonneg t)
  have hp₁_nn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ p₁ t :=
    (show p₁ 0 = 0 by simp only [p₁, zero_sub, Real.exp_zero, mul_one, neg_add_cancel]) ▸
      hp₁_mono self_mem_Ici ht ht
  let p₀ : ℝ → ℝ := fun t ↦ (t - 2) * Real.exp t + t + 2
  have hp₀_mono : MonotoneOn p₀ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt p₀ (p₁ t) t := by
      convert ((((hasDerivAt_id' t).sub_const 2).mul (Real.hasDerivAt_exp t)).add
        (hasDerivAt_id' t)).add_const 2 using 1
      dsimp only [p₁]; ring
    rw [hd.deriv]; exact hp₁_nn t ht.out.le
  have hp₀_nn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ p₀ t :=
    (show p₀ 0 = 0 by simp only [p₀, zero_sub, Real.exp_zero, mul_one, add_zero, neg_add_cancel]) ▸
      hp₀_mono self_mem_Ici ht ht
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) continuousOn_expQuadAux_Ici ?_ ?_
  · rw [interior_Ici]; intro t ht
    have hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ (Real.exp s - 1 - s) / s ^ 2) t :=
      (((Real.differentiableAt_exp.sub (differentiableAt_const 1)).sub differentiableAt_id).div
        (differentiableAt_id.pow 2) (pow_ne_zero 2 ht.out.ne'))
    exact ((eventually_expQuadAux_eq_𝓝 ht.out).differentiableAt_iff.mpr
      hdiff).differentiableWithinAt
  · rw [interior_Ici]; intro t ht
    have hd : HasDerivAt (fun s : ℝ ↦ (Real.exp s - 1 - s) / s ^ 2) (t * p₀ t / t ^ 4) t := by
      have hnum : HasDerivAt (fun s : ℝ ↦ Real.exp s - 1 - s) (Real.exp t - 1) t := by
        convert ((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id' t) using 1
      have hden : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 t
      convert hnum.div hden (pow_ne_zero 2 ht.out.ne') using 1
      dsimp only [p₀]; field_simp [ht.out.ne']; ring
    rw [(eventually_expQuadAux_eq_𝓝 ht.out).deriv_eq, hd.deriv]
    exact div_nonneg (mul_nonneg ht.out.le (hp₀_nn t ht.out.le)) (by positivity)

private lemma logAdjuster_ofReal_eq_expQuadAux {u : ℝ} (hu : 1 ≤ u) :
    logAdjuster (ENNReal.ofReal u) = ENNReal.ofReal (expQuadAux (Real.log u)) := by
  rcases hu.eq_or_lt with rfl | hu_gt
  · simp only [ENNReal.ofReal_one, logAdjuster_one, Real.log_one, expQuadAux, le_refl, ↓reduceIte]
  · have hlog_pos : 0 < Real.log u := Real.log_pos hu_gt
    rw [logAdjuster_ofReal_of_gt_one hu_gt, expQuadAux, ite_eq_right (not_le.mpr hlog_pos),
      Real.exp_log (zero_lt_one.trans hu_gt)]

/-- **Admissibility of the logarithmic adjuster $A_1(u) = (u - 1 - \log u) / (\log u)^2$**. -/
theorem isAdmissibleAdjuster_logAdjuster : IsAdmissibleAdjuster logAdjuster := by
  refine ⟨?_, ?_, ?_, logAdjuster_top, ?_⟩
  · -- Step 1: Monotonicity on `[1, ∞]` via `expQuadAux ∘ log`.
    intro x hx y hy hxy
    by_cases hytop : y = ⊤
    · simp only [hytop, logAdjuster_top, le_top]
    · have hxtop : x ≠ ⊤ := ne_top_of_le_ne_top hytop hxy
      have hu : 1 ≤ x.toReal := by
        simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hxtop hx
      have hv : 1 ≤ y.toReal := by
        simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hytop hy
      rw [← ENNReal.ofReal_toReal hxtop, ← ENNReal.ofReal_toReal hytop,
        logAdjuster_ofReal_eq_expQuadAux hu, logAdjuster_ofReal_eq_expQuadAux hv]
      exact ENNReal.ofReal_le_ofReal (monotoneOn_expQuadAux_Ici
        (Real.log_nonneg hu) (Real.log_nonneg hv)
        (Real.log_le_log (zero_lt_one.trans_le hu) (ENNReal.toReal_mono hytop hxy)))
  · -- Step 2: Right-continuity on `[1, ∞)` via `expQuadAux ∘ log`.
    intro u hu
    have hlog_cont : ContinuousWithinAt Real.log (Set.Ici u) u :=
      (Real.continuousAt_log (zero_lt_one.trans_le hu).ne').continuousWithinAt
    have hmaps : MapsTo Real.log (Set.Ici u) (Set.Ici 0) :=
      fun _ hv ↦ Real.log_nonneg (hu.trans hv)
    have hcont_comp : ContinuousWithinAt (fun v : ℝ ↦ ENNReal.ofReal (expQuadAux (Real.log v)))
        (Set.Ici u) u :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((continuousOn_expQuadAux_Ici _ (Real.log_nonneg hu)).comp hlog_cont hmaps)
    exact hcont_comp.congr (fun _ hv ↦ logAdjuster_ofReal_eq_expQuadAux (hu.trans hv))
      (logAdjuster_ofReal_eq_expQuadAux hu)
  · -- Step 3: Divergence to `⊤` as `u → ∞`.
    have hlim_aux : Tendsto expQuadAux atTop atTop := by
      refine tendsto_atTop_mono' atTop (f₁ := fun t : ℝ ↦ 1 / 2 + t / 6) ?_
        (tendsto_atTop_add_const_left atTop (1 / 2) (tendsto_id.atTop_mul_const (by positivity)))
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [expQuadAux, ite_eq_right (not_le.mpr ht)]
      have hs := Real.sum_le_exp_of_nonneg ht.le 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
        Nat.factorial, Nat.cast_one, div_one, zero_add, pow_one] at hs
      rw [le_div_iff₀ (sq_pos_of_pos ht)]; nlinarith [sq_pos_of_pos ht]
    refine (ENNReal.tendsto_ofReal_atTop.comp (hlim_aux.comp Real.tendsto_log_atTop)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with u hu
      using (logAdjuster_ofReal_eq_expQuadAux hu).symm
  · -- Step 4: Exact unit calibration via the antiderivative `G(u) = (1 - u) / (u log u)`.
    let G : ℝ → ℝ := fun u ↦ if u ≤ 1 then -1 else (1 - u) / (u * Real.log u)
    let G' : ℝ → ℝ := fun u ↦ (u - 1 - Real.log u) / (u ^ 2 * (Real.log u) ^ 2)
    have hG_cont : ContinuousWithinAt G (Set.Ici 1) 1 := by
      rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
      have hG1 : G 1 = -1 := by simp only [G, le_refl, ↓reduceIte]
      rw [hG1]
      have hslope : Tendsto (fun t : ℝ ↦ (1 - Real.exp t) / (Real.exp t * t))
          (𝓝[>] 0) (𝓝 (-1)) := by
        have hexp_slope : Tendsto (fun t : ℝ ↦ (Real.exp t - 1) / t) (𝓝[>] 0) (𝓝 1) := by
          have hup : Tendsto (fun t : ℝ ↦ 1 + 3 / 4 * t) (𝓝[>] 0) (𝓝 1) := by
            have hc : Tendsto (fun t : ℝ ↦ 1 + 3 / 4 * t) (𝓝 0) (𝓝 (1 + 3 / 4 * 0)) :=
              Continuous.tendsto (by fun_prop) 0
            simpa only [mul_zero, add_zero] using hc.mono_left nhdsWithin_le_nhds
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
          · filter_upwards [self_mem_nhdsWithin] with t ht
            rw [le_div_iff₀ ht.out]; linarith [Real.add_one_le_exp t]
          · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
            have hb := Real.exp_bound' ht.1.le ht.2 (n := 2) (by positivity)
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
              Nat.factorial, Nat.cast_one, div_one, zero_add, pow_one] at hb
            rw [div_le_iff₀ ht.1]; nlinarith [ht.1]
        have hinv : Tendsto (fun t : ℝ ↦ (Real.exp t)⁻¹) (𝓝[>] 0) (𝓝 (Real.exp 0)⁻¹) :=
          (Real.continuous_exp.continuousAt.inv₀ (Real.exp_ne_zero 0)).tendsto.mono_left
            nhdsWithin_le_nhds
        have h1 : Tendsto (fun t : ℝ ↦ -((Real.exp t - 1) / t) * (Real.exp t)⁻¹)
            (𝓝[>] 0) (𝓝 (-1)) := by
          simpa only [Real.exp_zero, inv_one, mul_one] using hexp_slope.neg.mul hinv
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        field_simp [ht.out.ne', Real.exp_ne_zero t]; ring
      have hlog_tend : Tendsto Real.log (𝓝[>] 1) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.log
          (by simpa only [Real.log_one] using
            (Real.continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with u hu using Real.log_pos hu.out)
      refine (hslope.comp hlog_tend).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp only [comp_apply, G, not_le.mpr hu.out, ↓reduceIte,
        Real.exp_log (zero_lt_one.trans hu.out)]
    have hG_deriv : ∀ u ∈ Set.Ioi (1 : ℝ), HasDerivAt G (G' u) u := fun u hu ↦ by
      have hu0 : 0 < u := zero_lt_one.trans hu
      have hlog_pos : 0 < Real.log u := Real.log_pos hu
      have hcongr : G =ᶠ[𝓝 u] fun v : ℝ ↦ (1 - v) / (v * Real.log v) := by
        filter_upwards [Ioi_mem_nhds hu] with v hv
        simp only [G, ite_eq_right (not_le.mpr hv.out)]
      have hnum : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) u := by
        convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u) using 1; ring
      have hden : HasDerivAt (fun v : ℝ ↦ v * Real.log v) (Real.log u + 1) u := by
        convert (hasDerivAt_id' u).mul (Real.hasDerivAt_log hu0.ne') using 1; field_simp [hu0.ne']
      refine hcongr.hasDerivAt_iff.mpr ?_
      convert hnum.div hden (mul_ne_zero hu0.ne' hlog_pos.ne') using 1
      dsimp only [G']; field_simp [hu0.ne', hlog_pos.ne']; ring
    have hG'_nn : ∀ u ∈ Set.Ioi (1 : ℝ), 0 ≤ G' u := fun u hu ↦
      div_nonneg (by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hu)]) (by positivity)
    have hG_top : Tendsto G atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ (u⁻¹ - 1) * (Real.log u)⁻¹) atTop (𝓝 ((0 - 1) * 0)) :=
        (tendsto_inv_atTop_zero.sub tendsto_const_nhds).mul
          (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
      have h1' : Tendsto (fun u : ℝ ↦ (u⁻¹ - 1) * (Real.log u)⁻¹) atTop (𝓝 0) := by
        simpa only [zero_sub, neg_mul, mul_zero, neg_zero] using h1
      refine h1'.congr' ?_
      filter_upwards [eventually_gt_atTop 1] with u hu
      have hu0 : 0 < u := zero_lt_one.trans hu
      have hlog : Real.log u ≠ 0 := (Real.log_pos hu).ne'
      dsimp only [G]; rw [ite_eq_right (not_le.mpr hu)]; field_simp [hu0.ne', hlog]
    have hint_G' := integrableOn_Ioi_deriv_of_nonneg hG_cont hG_deriv hG'_nn hG_top
    have hval_G' : ∫ u in Set.Ioi (1 : ℝ), G' u = 1 := by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg hG_cont hG_deriv hG'_nn hG_top]
      simp only [G, le_refl, ↓reduceIte, zero_sub, neg_neg]
    have hcongr : EqOn (fun u : ℝ ↦ logAdjuster (ENNReal.ofReal u) / ENNReal.ofReal (u ^ 2))
        (fun u : ℝ ↦ ENNReal.ofReal (G' u)) (Set.Ioi 1) := fun u hu ↦ by
      dsimp only [G']
      rw [logAdjuster_ofReal_of_gt_one hu,
        ← ENNReal.ofReal_div_of_pos (sq_pos_of_pos (zero_lt_one.trans hu)),
        div_div, mul_comm ((Real.log u) ^ 2) (u ^ 2)]
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))] G' := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hG'_nn u hu
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint_G' hnn_ae, hval_G', ENNReal.ofReal_one]

end ConcreteAdjusters

end PaperLib.ProbabilityTheory

end
