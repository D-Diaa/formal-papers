module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.RelaxationTime
public import PaperLib.Probability.MixingCutoff.SeparationDistance
public import PaperLib.Probability.CoveringHittingTimes.MultipleWalks
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Separation Times, Partial Mixing Times, and Large-Set Hitting and Covering Parameters

This module develops discrete-time separation, positive-step separation, and partial mixing times
for finite-state Markov chains, spectral positivity for lazy reversible transition matrices, and
kernel-level large-set hitting, partial-hitting, and multi-walk covering parameters on general
measurable state spaces.

## Main declarations

* `PaperLib.Matrix`:
  - `PaperLib.Matrix.separationTime`, `PaperLib.Matrix.posSeparationTime`,
    `PaperLib.Matrix.stdMixingTime`, `PaperLib.Matrix.stdSeparationTime`,
    `PaperLib.Matrix.partialMixingTime`, together with unfolding `_def` lemmas, guarded attainment,
    monotonicity/antitonicity, `k > 0`-guarded fraction comparisons, and comparisons
    `PaperLib.Matrix.mixingTime_le_separationTime`,
    `PaperLib.Matrix.separationTime_le_posSeparationTime`,
    `PaperLib.Matrix.mixingTime_le_posSeparationTime`,
    `PaperLib.Matrix.posSeparationTime_eq_separationTime_of_lt`,
    `PaperLib.Matrix.separationTime_le_partialMixingTime`, and
    `PaperLib.Matrix.mixingTime_le_partialMixingTime`.
  - `PaperLib.Matrix.mem_spectrum_lazyChain_iff`,
    `PaperLib.Matrix.eigenvalue_mem_Icc_zero_one_of_isReversibleMeasure_lazyChain`,
    `PaperLib.Matrix.secondEigenvalueAbs_lazyChain_eq_secondEigenvalue`, and
    `PaperLib.Matrix.relaxationTime_lazyChain_eq_inv_one_sub_secondEigenvalue`: spectral
    localization in $[0, 1]$ for lazy reversible Markov chains.
* `PaperLib.ProbabilityTheory.Kernel`:
  - `PaperLib.ProbabilityTheory.Kernel.largeSetHittingTime`,
    `PaperLib.ProbabilityTheory.Kernel.stdLargeSetHittingTime`,
    `PaperLib.ProbabilityTheory.Kernel.largeHitTime`,
    `PaperLib.ProbabilityTheory.Kernel.stdLargeHitTime`,
    `PaperLib.ProbabilityTheory.Kernel.largeCoverTime`, and
    `PaperLib.ProbabilityTheory.Kernel.stdLargeCoverTime`, together with unfolding `_def` lemmas
    and monotonicity/antitonicity theorems in mass thresholds, hitting-probability thresholds,
    walk counts, and boundary maps.

All results are proved under standard Lean axioms.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal
open Finset MeasureTheory ProbabilityTheory TauCeti.Probability

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Separation time, positive-step separation time, and partial mixing time -/

section SeparationAndPartialMixing

variable {S : Type*} [Fintype S]

/-- Discrete-time separation mixing time at threshold $\varepsilon$:
$t_{\mathrm{sep}}(\varepsilon) = \inf \{ t \in \mathbb{N} : s(t) \le \varepsilon \}$
(guarded by nonemptiness of the threshold set). -/
noncomputable def separationTime (P : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | P.maxSepDist π t ≤ ε}

/-- Definitional unfolding of `PaperLib.Matrix.separationTime`. -/
theorem separationTime_def (P : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) :
    separationTime P π ε = sInf {t : ℕ | P.maxSepDist π t ≤ ε} := by
  rfl

/-- Positive-step discrete-time separation mixing time at threshold $\varepsilon$:
$t_{\mathrm{sep}}^{+}(\varepsilon) =
\inf \{ t \in \mathbb{N} : t \ge 1 \land s(t) \le \varepsilon \}$
(guarded by nonemptiness of the defining set). -/
noncomputable def posSeparationTime (P : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ P.maxSepDist π t ≤ ε}

/-- Definitional unfolding of `PaperLib.Matrix.posSeparationTime`. -/
theorem posSeparationTime_def (P : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) :
    posSeparationTime P π ε = sInf {t : ℕ | 1 ≤ t ∧ P.maxSepDist π t ≤ ε} := by
  rfl

/-- Standard total-variation mixing time $t_{\mathrm{mix}} = t_{\mathrm{mix}}(1 / 4)$. -/
noncomputable def stdMixingTime [DecidableEq S] (P : Matrix S S ℝ) (π : S → ℝ) : ℕ :=
  P.mixingTime π (1 / 4)

/-- Definitional unfolding of `PaperLib.Matrix.stdMixingTime`. -/
theorem stdMixingTime_def [DecidableEq S] (P : Matrix S S ℝ) (π : S → ℝ) :
    stdMixingTime P π = P.mixingTime π (1 / 4) := by
  rfl

/-- Standard separation mixing time $t_{\mathrm{sep}} = t_{\mathrm{sep}}(e^{-1})$. -/
noncomputable def stdSeparationTime (P : Matrix S S ℝ) (π : S → ℝ) : ℕ :=
  separationTime P π (Real.exp (-1))

/-- Definitional unfolding of `PaperLib.Matrix.stdSeparationTime`. -/
theorem stdSeparationTime_def (P : Matrix S S ℝ) (π : S → ℝ) :
    stdSeparationTime P π = separationTime P π (Real.exp (-1)) := by
  rfl

/-- Partial separation mixing time at fraction $\tilde{k} / k$ for positive $k$:
$t_{\mathrm{sep}}^{+}(1 - \tilde{k} / k) =
\inf \{ t \ge 1 : s(t) \le 1 - \tilde{k} / k \}$ when $k > 0$, totalized to $0$ at $k = 0$
(and guarded by nonemptiness of the defining set). -/
noncomputable def partialMixingTime (P : Matrix S S ℝ) (π : S → ℝ) (kTilde k : ℕ) : ℕ :=
  if k = 0 then 0 else posSeparationTime P π (1 - (kTilde : ℝ) / (k : ℝ))

/-- Definitional unfolding of `PaperLib.Matrix.partialMixingTime`. -/
theorem partialMixingTime_def (P : Matrix S S ℝ) (π : S → ℝ) (kTilde k : ℕ) :
    partialMixingTime P π kTilde k =
      if k = 0 then 0 else posSeparationTime P π (1 - (kTilde : ℝ) / (k : ℝ)) := by
  rfl

/-- Totalization value of `PaperLib.Matrix.partialMixingTime` at $k = 0$. -/
@[simp]
theorem partialMixingTime_zero_right (P : Matrix S S ℝ) (π : S → ℝ) (kTilde : ℕ) :
    partialMixingTime P π kTilde 0 = 0 := by
  simp [partialMixingTime_def]

/-- For positive $k$, `PaperLib.Matrix.partialMixingTime` reduces to
`PaperLib.Matrix.posSeparationTime` at threshold $1 - \tilde{k} / k$. -/
theorem partialMixingTime_eq_posSeparationTime (P : Matrix S S ℝ) (π : S → ℝ) (kTilde : ℕ)
    {k : ℕ} (hk : 0 < k) :
    partialMixingTime P π kTilde k = posSeparationTime P π (1 - (kTilde : ℝ) / (k : ℝ)) := by
  simp [partialMixingTime_def, Nat.ne_of_gt hk]

/-- Any step achieving `P.maxSepDist π t ≤ ε` upper-bounds `separationTime P π ε`. -/
theorem separationTime_le_of_maxSepDist_le {P : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ} {t : ℕ}
    (ht : P.maxSepDist π t ≤ ε) : separationTime P π ε ≤ t :=
  Nat.sInf_le ht

/-- Guarded attainment for `PaperLib.Matrix.separationTime`. -/
theorem maxSepDist_separationTime_le {P : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ}
    (h : {t : ℕ | P.maxSepDist π t ≤ ε}.Nonempty) :
    P.maxSepDist π (separationTime P π ε) ≤ ε :=
  Nat.sInf_mem h

/-- `PaperLib.Matrix.separationTime` is antitone in the threshold $\varepsilon$ whenever the tighter
threshold is attainable. -/
theorem separationTime_antitone {P : Matrix S S ℝ} {π : S → ℝ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (h : {t : ℕ | P.maxSepDist π t ≤ ε₁}.Nonempty) :
    separationTime P π ε₂ ≤ separationTime P π ε₁ :=
  separationTime_le_of_maxSepDist_le ((maxSepDist_separationTime_le h).trans hε)

/-- Total-variation mixing time is bounded above by separation mixing time at the same threshold
whenever the separation threshold is attainable. -/
theorem mixingTime_le_separationTime [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ}
    (hP : IsStochasticMatrix P) (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y)
    (hsep : {t : ℕ | P.maxSepDist π t ≤ ε}.Nonempty) :
    P.mixingTime π ε ≤ separationTime P π ε :=
  mixingTime_le_of_le
    ((maxTvDist_le_maxSepDist hP hπ hπ_pos _).trans (maxSepDist_separationTime_le hsep))

/-- Any step $t \ge 1$ achieving `P.maxSepDist π t ≤ ε` upper-bounds
`posSeparationTime P π ε`. -/
theorem posSeparationTime_le_of_maxSepDist_le {P : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ} {t : ℕ}
    (ht1 : 1 ≤ t) (ht : P.maxSepDist π t ≤ ε) : posSeparationTime P π ε ≤ t :=
  Nat.sInf_le ⟨ht1, ht⟩

/-- Guarded lower bound `1 ≤ posSeparationTime P π ε`. -/
theorem one_le_posSeparationTime {P : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ}
    (h : {t : ℕ | 1 ≤ t ∧ P.maxSepDist π t ≤ ε}.Nonempty) :
    1 ≤ posSeparationTime P π ε :=
  (Nat.sInf_mem h).1

/-- Guarded attainment for `PaperLib.Matrix.posSeparationTime`. -/
theorem maxSepDist_posSeparationTime_le {P : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ}
    (h : {t : ℕ | 1 ≤ t ∧ P.maxSepDist π t ≤ ε}.Nonempty) :
    P.maxSepDist π (posSeparationTime P π ε) ≤ ε :=
  (Nat.sInf_mem h).2

/-- Separation time is at most positive-step separation time at the same threshold whenever the
positive-step threshold set is nonempty. -/
theorem separationTime_le_posSeparationTime {P : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ}
    (h : {t : ℕ | 1 ≤ t ∧ P.maxSepDist π t ≤ ε}.Nonempty) :
    separationTime P π ε ≤ posSeparationTime P π ε :=
  separationTime_le_of_maxSepDist_le (maxSepDist_posSeparationTime_le h)

/-- Total-variation mixing time is at most positive-step separation time at the same threshold
whenever the positive-step threshold set is nonempty. -/
theorem mixingTime_le_posSeparationTime [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ}
    (hP : IsStochasticMatrix P) (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y)
    (h : {t : ℕ | 1 ≤ t ∧ P.maxSepDist π t ≤ ε}.Nonempty) :
    P.mixingTime π ε ≤ posSeparationTime P π ε :=
  (mixingTime_le_separationTime hP hπ hπ_pos ⟨_, maxSepDist_posSeparationTime_le h⟩).trans
    (separationTime_le_posSeparationTime h)

/-- `PaperLib.Matrix.posSeparationTime` is antitone in the threshold $\varepsilon$ whenever the
tighter threshold is attainable at a positive step. -/
theorem posSeparationTime_antitone {P : Matrix S S ℝ} {π : S → ℝ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (h : {t : ℕ | 1 ≤ t ∧ P.maxSepDist π t ≤ ε₁}.Nonempty) :
    posSeparationTime P π ε₂ ≤ posSeparationTime P π ε₁ :=
  posSeparationTime_le_of_maxSepDist_le (one_le_posSeparationTime h)
    ((maxSepDist_posSeparationTime_le h).trans hε)

/-- When $\varepsilon < s(0)$, step $0$ does not attain threshold $\varepsilon$, so
`posSeparationTime` agrees with `separationTime`. -/
theorem posSeparationTime_eq_separationTime_of_lt {P : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ}
    (h0 : ε < P.maxSepDist π 0) :
    posSeparationTime P π ε = separationTime P π ε := by
  rw [posSeparationTime_def, separationTime_def]
  congr 1
  ext t
  constructor
  · exact fun h ↦ h.2
  · intro ht
    refine ⟨Nat.pos_of_ne_zero ?_, ht⟩
    rintro rfl
    exact h0.not_ge ht

/-- Any step $t \ge 1$ achieving `P.maxSepDist π t ≤ 1 - kTilde / k` for positive $k$
upper-bounds `partialMixingTime P π kTilde k`. -/
theorem partialMixingTime_le_of_maxSepDist_le {P : Matrix S S ℝ} {π : S → ℝ} {kTilde k t : ℕ}
    (hk : 0 < k) (ht1 : 1 ≤ t) (ht : P.maxSepDist π t ≤ 1 - (kTilde : ℝ) / (k : ℝ)) :
    partialMixingTime P π kTilde k ≤ t := by
  rw [partialMixingTime_eq_posSeparationTime P π kTilde hk]
  exact posSeparationTime_le_of_maxSepDist_le ht1 ht

/-- Guarded lower bound `1 ≤ partialMixingTime P π kTilde k` for positive $k$. -/
theorem one_le_partialMixingTime {P : Matrix S S ℝ} {π : S → ℝ} {kTilde k : ℕ} (hk : 0 < k)
    (h : {t : ℕ | 1 ≤ t ∧ P.maxSepDist π t ≤ 1 - (kTilde : ℝ) / (k : ℝ)}.Nonempty) :
    1 ≤ partialMixingTime P π kTilde k := by
  rw [partialMixingTime_eq_posSeparationTime P π kTilde hk]
  exact one_le_posSeparationTime h

/-- Guarded attainment for `PaperLib.Matrix.partialMixingTime` at positive $k$. -/
theorem maxSepDist_partialMixingTime_le {P : Matrix S S ℝ} {π : S → ℝ} {kTilde k : ℕ} (hk : 0 < k)
    (h : {t : ℕ | 1 ≤ t ∧ P.maxSepDist π t ≤ 1 - (kTilde : ℝ) / (k : ℝ)}.Nonempty) :
    P.maxSepDist π (partialMixingTime P π kTilde k) ≤ 1 - (kTilde : ℝ) / (k : ℝ) := by
  rw [partialMixingTime_eq_posSeparationTime P π kTilde hk]
  exact maxSepDist_posSeparationTime_le h

/-- Separation time at threshold $1 - \tilde{k} / k$ is at most `partialMixingTime` for
positive $k$. -/
theorem separationTime_le_partialMixingTime {P : Matrix S S ℝ} {π : S → ℝ} {kTilde k : ℕ}
    (hk : 0 < k)
    (h : {t : ℕ | 1 ≤ t ∧ P.maxSepDist π t ≤ 1 - (kTilde : ℝ) / (k : ℝ)}.Nonempty) :
    separationTime P π (1 - (kTilde : ℝ) / (k : ℝ)) ≤ partialMixingTime P π kTilde k := by
  rw [partialMixingTime_eq_posSeparationTime P π kTilde hk]
  exact separationTime_le_posSeparationTime h

/-- Total-variation mixing time at threshold $1 - \tilde{k} / k$ is at most
`partialMixingTime` for positive $k$. -/
theorem mixingTime_le_partialMixingTime [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    {kTilde k : ℕ} (hk : 0 < k) (hP : IsStochasticMatrix P) (hπ : IsProbDist π)
    (hπ_pos : ∀ y, 0 < π y)
    (h : {t : ℕ | 1 ≤ t ∧ P.maxSepDist π t ≤ 1 - (kTilde : ℝ) / (k : ℝ)}.Nonempty) :
    P.mixingTime π (1 - (kTilde : ℝ) / (k : ℝ)) ≤ partialMixingTime P π kTilde k := by
  rw [partialMixingTime_eq_posSeparationTime P π kTilde hk]
  exact mixingTime_le_posSeparationTime hP hπ hπ_pos h

/-- `PaperLib.Matrix.partialMixingTime` is monotone in its numerator parameter $\tilde{k}$ for
positive $k$ whenever the larger numerator threshold is attainable. -/
theorem partialMixingTime_mono_left {P : Matrix S S ℝ} {π : S → ℝ} {k₁ k₂ k : ℕ}
    (hk_pos : 0 < k) (hk : k₁ ≤ k₂)
    (h : {t : ℕ | 1 ≤ t ∧ P.maxSepDist π t ≤ 1 - (k₂ : ℝ) / (k : ℝ)}.Nonempty) :
    partialMixingTime P π k₁ k ≤ partialMixingTime P π k₂ k := by
  rw [partialMixingTime_eq_posSeparationTime P π k₁ hk_pos,
    partialMixingTime_eq_posSeparationTime P π k₂ hk_pos]
  refine posSeparationTime_antitone ?_ h
  have hdiv : (k₁ : ℝ) / (k : ℝ) ≤ (k₂ : ℝ) / (k : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (Nat.cast_nonneg k)
  linarith

/-- `PaperLib.Matrix.partialMixingTime` is antitone in its positive denominator parameter $k$
whenever the tighter denominator threshold is attainable. -/
theorem partialMixingTime_anti_right {P : Matrix S S ℝ} {π : S → ℝ} {kTilde k₁ k₂ : ℕ}
    (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂)
    (h : {t : ℕ | 1 ≤ t ∧ P.maxSepDist π t ≤ 1 - (kTilde : ℝ) / (k₁ : ℝ)}.Nonempty) :
    partialMixingTime P π kTilde k₂ ≤ partialMixingTime P π kTilde k₁ := by
  have hk₂ : 0 < k₂ := hk₁.trans_le hk₁₂
  rw [partialMixingTime_eq_posSeparationTime P π kTilde hk₂,
    partialMixingTime_eq_posSeparationTime P π kTilde hk₁]
  refine posSeparationTime_antitone ?_ h
  have hdiv : (kTilde : ℝ) / (k₂ : ℝ) ≤ (kTilde : ℝ) / (k₁ : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg kTilde) (Nat.cast_pos.mpr hk₁)
      (Nat.cast_le.mpr hk₁₂)
  linarith

end SeparationAndPartialMixing

/-! ### 2. Spectral localization in $[0, 1]$ for lazy reversible chains -/

section LazyReversibleSpectrum

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma lazyChain_map_complex_mulVec (P : Matrix S S ℝ) (v : S → ℂ) :
    (P.lazyChain.map Complex.ofReal) *ᵥ v =
      (1 / 2 : ℂ) • (v + (P.map Complex.ofReal) *ᵥ v) := by
  ext x
  simp only [mulVec, dotProduct, map_apply, lazyChain_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_add]
  have hite (y : S) : Complex.ofReal (if x = y then (1 : ℝ) else 0) =
      if x = y then (1 : ℂ) else 0 := by
    split_ifs <;> simp
  calc ∑ y : S, (1 / 2 : ℂ) * (Complex.ofReal (if x = y then (1 : ℝ) else 0) + P x y) * v y
      = ∑ y : S, ((1 / 2 : ℂ) * ((if x = y then (1 : ℂ) else 0) * v y) +
          (1 / 2 : ℂ) * ((P x y : ℂ) * v y)) := by
        refine sum_congr rfl fun y _ ↦ ?_
        rw [hite y]; ring
    _ = (1 / 2 : ℂ) * (∑ y : S, (if x = y then (1 : ℂ) else 0) * v y) +
          (1 / 2 : ℂ) * (∑ y : S, (P x y : ℂ) * v y) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ = (1 / 2 : ℂ) * (v x + ∑ y : S, (P x y : ℂ) * v y) := by
        simp [mul_add]

/-- Spectral shift for lazy chains: $\mu$ is an eigenvalue of $P_{\mathrm{lazy}} = \frac{1}{2}(I+P)$
over $\mathbb{C}$ if and only if $2\mu - 1$ is an eigenvalue of $P$ over $\mathbb{C}$. -/
theorem mem_spectrum_lazyChain_iff {P : Matrix S S ℝ} {μ : ℂ} :
    μ ∈ spectrum ℂ (P.lazyChain.map Complex.ofReal) ↔
      2 * μ - 1 ∈ spectrum ℂ (P.map Complex.ofReal) := by
  simp only [mem_spectrum_iff_exists_mulVec_eq_smul]
  constructor
  · rintro ⟨v, hv, hmv⟩
    refine ⟨v, hv, ?_⟩
    rw [lazyChain_map_complex_mulVec] at hmv
    ext x
    have hx := congrFun hmv x
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hx ⊢
    linear_combination 2 * hx
  · rintro ⟨v, hv, hmv⟩
    refine ⟨v, hv, ?_⟩
    rw [lazyChain_map_complex_mulVec]
    ext x
    have hx := congrFun hmv x
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hx ⊢
    linear_combination (1 / 2 : ℂ) * hx

/-- Every complex eigenvalue of the lazy chain `P.lazyChain` of a reversible row-stochastic matrix
with strictly positive weight $\pi$ is real and lies in $[0, 1]$. -/
theorem eigenvalue_mem_Icc_zero_one_of_isReversibleMeasure_lazyChain {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (P.lazyChain.map Complex.ofReal)) :
    μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re ≤ 1 := by
  have him : μ.im = 0 :=
    im_eq_zero_of_mem_spectrum_of_isReversibleMeasure (isReversibleMeasure_lazyChain hrev) hπ hμ
  have hnorm : ‖2 * μ - 1‖ ≤ 1 :=
    norm_le_one_of_mem_spectrum_of_isStochasticMatrix hP (mem_spectrum_lazyChain_iff.mp hμ)
  have hre : (2 * μ - 1 : ℂ) = ((2 * μ.re - 1 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simp [him]
  rw [hre, Complex.norm_real, Real.norm_eq_abs, abs_le] at hnorm
  exact ⟨him, by linarith, by linarith⟩

/-- For the lazy chain of a reversible row-stochastic matrix with strictly positive $\pi$,
`secondEigenvalueAbs P.lazyChain` equals `secondEigenvalue P.lazyChain`. -/
theorem secondEigenvalueAbs_lazyChain_eq_secondEigenvalue {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) :
    P.lazyChain.secondEigenvalueAbs = P.lazyChain.secondEigenvalue := by
  rw [secondEigenvalueAbs_def, secondEigenvalue_def]
  congr 1
  ext r
  have hmap : (P.lazyChain.map Complex.ofReal).charpoly =
      P.lazyChain.charpoly.map Complex.ofRealHom :=
    _root_.Matrix.charpoly_map P.lazyChain Complex.ofRealHom
  have hrm : (P.lazyChain.map Complex.ofReal).charpoly.rootMultiplicity (1 : ℂ) =
      P.lazyChain.charpoly.rootMultiplicity (1 : ℝ) := by
    rw [hmap, ← map_one Complex.ofRealHom]
    exact (Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective 1).symm
  constructor
  · rintro ⟨μ, hcond, rfl⟩
    rcases hcond with ⟨hne, hroot⟩ | ⟨rfl, hmult⟩
    · have hspec : μ ∈ spectrum ℂ (P.lazyChain.map Complex.ofReal) :=
        mem_spectrum_iff_isRoot_charpoly.mpr hroot
      obtain ⟨him, hre0, _⟩ :=
        eigenvalue_mem_Icc_zero_one_of_isReversibleMeasure_lazyChain hP hrev hπ hspec
      have hμeq : μ = (μ.re : ℂ) := Complex.ext (by simp) (by simp [him])
      have hnorm : ‖μ‖ = μ.re := by
        conv_lhs => rw [hμeq]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre0]
      rw [hnorm]
      left
      refine ⟨fun h1 ↦ hne (hμeq.trans (by simp [h1])), ?_⟩
      rw [hmap, hμeq, Polynomial.IsRoot.def,
        show (μ.re : ℂ) = Complex.ofRealHom μ.re from rfl, Polynomial.eval_map_apply] at hroot
      exact Complex.ofReal_eq_zero.mp hroot
    · right
      rw [norm_one, hrm] at *
      exact ⟨rfl, hmult⟩
  · rintro (⟨hne, hroot⟩ | ⟨rfl, hmult⟩)
    · have hrootC : (P.lazyChain.map Complex.ofReal).charpoly.IsRoot (r : ℂ) := by
        rw [hmap, Polynomial.IsRoot.def, show (r : ℂ) = Complex.ofRealHom r from rfl,
          Polynomial.eval_map_apply, hroot, map_zero]
      have hspec : (r : ℂ) ∈ spectrum ℂ (P.lazyChain.map Complex.ofReal) :=
        mem_spectrum_iff_isRoot_charpoly.mpr hrootC
      obtain ⟨_, hre0, _⟩ :=
        eigenvalue_mem_Icc_zero_one_of_isReversibleMeasure_lazyChain hP hrev hπ hspec
      refine ⟨(r : ℂ), Or.inl ⟨fun h1 ↦ hne (Complex.ofReal_injective h1), hrootC⟩, ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by simpa using hre0)]
    · exact ⟨1, Or.inr ⟨rfl, hrm.symm ▸ hmult⟩, by simp⟩

/-- Relaxation time of a lazy reversible chain expressed via `Matrix.secondEigenvalue`. -/
theorem relaxationTime_lazyChain_eq_inv_one_sub_secondEigenvalue {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) :
    P.lazyChain.relaxationTime = 1 / (1 - P.lazyChain.secondEigenvalue) := by
  rw [relaxationTime_def, absSpectralGap_def,
    secondEigenvalueAbs_lazyChain_eq_secondEigenvalue hP hrev hπ]

end LazyReversibleSpectrum

end PaperLib.Matrix

namespace PaperLib.ProbabilityTheory.Kernel

open _root_.ProbabilityTheory.Kernel

/-! ### 3. Large-set hitting time, large-hit time, and large-set cover time -/

section LargeSetTimes

variable {S : Type*} [MeasurableSpace S]

/-- Worst-case expected hitting time of sets of stationary measure at least $\alpha$:
$t_{\mathrm{hit}}(\alpha) = \sup_{u \in S,\, \pi(A) \ge \alpha} \mathbb{E}_u[H_A]$. -/
noncomputable def largeSetHittingTime (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S)
    (α : ℝ) : ℝ≥0∞ :=
  ⨆ (u : S) (A : Set S) (_ : α ≤ π.real A), κ.meanSetHittingTime A u

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.Kernel.largeSetHittingTime`. -/
theorem largeSetHittingTime_def (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S) (α : ℝ) :
    largeSetHittingTime κ π α =
      ⨆ (u : S) (A : Set S) (_ : α ≤ π.real A), κ.meanSetHittingTime A u := by
  rfl

/-- Standard large-set hitting time at threshold $\alpha = 1 / 4$. -/
noncomputable def stdLargeSetHittingTime (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S) :
    ℝ≥0∞ :=
  largeSetHittingTime κ π (1 / 4)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.Kernel.stdLargeSetHittingTime`. -/
theorem stdLargeSetHittingTime_def (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S) :
    stdLargeSetHittingTime κ π = largeSetHittingTime κ π (1 / 4) := by
  rfl

/-- Expected hitting time of any set with $\pi(A) \ge \alpha$ is bounded by
`largeSetHittingTime`. -/
theorem meanSetHittingTime_le_largeSetHittingTime (κ : Kernel S S) [IsMarkovKernel κ]
    (π : Measure S) {α : ℝ} {A : Set S} (hA : α ≤ π.real A) (u : S) :
    κ.meanSetHittingTime A u ≤ largeSetHittingTime κ π α := by
  rw [largeSetHittingTime_def]
  exact le_iSup_of_le u (le_iSup_of_le A (le_iSup_of_le hA le_rfl))

/-- Universal characterization of upper bounds on `largeSetHittingTime`. -/
theorem largeSetHittingTime_le_iff (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S)
    {α : ℝ} {c : ℝ≥0∞} :
    largeSetHittingTime κ π α ≤ c ↔
      ∀ (u : S) (A : Set S), α ≤ π.real A → κ.meanSetHittingTime A u ≤ c := by
  rw [largeSetHittingTime_def]
  simp only [iSup_le_iff]

/-- `largeSetHittingTime` is antitone in the measure threshold $\alpha$. -/
theorem largeSetHittingTime_antitone (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S) :
    Antitone (largeSetHittingTime κ π) := fun _ _ hα ↦ by
  rw [largeSetHittingTime_le_iff]
  exact fun u A hA ↦ meanSetHittingTime_le_largeSetHittingTime κ π (hα.trans hA) u

/-- Large-set hitting quantile time at mass threshold $\alpha$ and hitting-probability
threshold $p$: the least step $t \ge 1$ by which every starting state hits every set $A$ with
$\pi_{\mathbb{R}}(A) \ge \alpha$ with probability at least $p$
(guarded by nonemptiness of the defining set). -/
noncomputable def largeHitTime (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S)
    (α p : ℝ) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ ∀ (u : S) (A : Set S), α ≤ π.real A →
    p ≤ (markovChainLaw (Measure.dirac u) κ).real
      {w | MeasureTheory.hittingAfter (fun n w ↦ w n) A 0 w ≤ (t : WithTop ℕ)}}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.Kernel.largeHitTime`. -/
theorem largeHitTime_def (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S) (α p : ℝ) :
    largeHitTime κ π α p =
      sInf {t : ℕ | 1 ≤ t ∧ ∀ (u : S) (A : Set S), α ≤ π.real A →
        p ≤ (markovChainLaw (Measure.dirac u) κ).real
          {w | MeasureTheory.hittingAfter (fun n w ↦ w n) A 0 w ≤ (t : WithTop ℕ)}} := by
  rfl

/-- Standard large-set hitting quantile time at mass threshold $\alpha = 1 / 4$ and
hitting-probability threshold $p$. -/
noncomputable def stdLargeHitTime (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S)
    (p : ℝ) : ℕ :=
  largeHitTime κ π (1 / 4) p

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.Kernel.stdLargeHitTime`. -/
theorem stdLargeHitTime_def (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S) (p : ℝ) :
    stdLargeHitTime κ π p = largeHitTime κ π (1 / 4) p := by
  rfl

/-- Any time $t \ge 1$ achieving hitting probability $\ge p$ for all sets of measure $\ge \alpha$
upper-bounds `largeHitTime`. -/
theorem largeHitTime_le_of_forall {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
    {α p : ℝ} {t : ℕ} (ht1 : 1 ≤ t)
    (h : ∀ (u : S) (A : Set S), α ≤ π.real A →
      p ≤ (markovChainLaw (Measure.dirac u) κ).real
        {w | MeasureTheory.hittingAfter (fun n w ↦ w n) A 0 w ≤ (t : WithTop ℕ)}) :
    largeHitTime κ π α p ≤ t :=
  Nat.sInf_le ⟨ht1, h⟩

/-- Guarded lower bound `1 ≤ largeHitTime κ π α p`. -/
theorem one_le_largeHitTime {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} {α p : ℝ}
    (h : {t : ℕ | 1 ≤ t ∧ ∀ (u : S) (A : Set S), α ≤ π.real A →
      p ≤ (markovChainLaw (Measure.dirac u) κ).real
        {w | MeasureTheory.hittingAfter (fun n w ↦ w n) A 0 w ≤ (t : WithTop ℕ)}}.Nonempty) :
    1 ≤ largeHitTime κ π α p :=
  (Nat.sInf_mem h).1

/-- Guarded attainment for `PaperLib.ProbabilityTheory.Kernel.largeHitTime`. -/
theorem largeHitTime_spec {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} {α p : ℝ}
    (h : {t : ℕ | 1 ≤ t ∧ ∀ (u : S) (A : Set S), α ≤ π.real A →
      p ≤ (markovChainLaw (Measure.dirac u) κ).real
        {w | MeasureTheory.hittingAfter (fun n w ↦ w n) A 0 w ≤ (t : WithTop ℕ)}}.Nonempty)
    (u : S) (A : Set S) (hA : α ≤ π.real A) :
    p ≤ (markovChainLaw (Measure.dirac u) κ).real
      {w | MeasureTheory.hittingAfter (fun n w ↦ w n) A 0 w ≤
        (largeHitTime κ π α p : WithTop ℕ)} :=
  (Nat.sInf_mem h).2 u A hA

/-- `largeHitTime` is antitone in the mass threshold $\alpha$ whenever the smaller mass threshold
is attainable. -/
theorem largeHitTime_anti_left {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
    {α₁ α₂ p : ℝ} (hα : α₁ ≤ α₂)
    (h : {t : ℕ | 1 ≤ t ∧ ∀ (u : S) (A : Set S), α₁ ≤ π.real A →
      p ≤ (markovChainLaw (Measure.dirac u) κ).real
        {w | MeasureTheory.hittingAfter (fun n w ↦ w n) A 0 w ≤ (t : WithTop ℕ)}}.Nonempty) :
    largeHitTime κ π α₂ p ≤ largeHitTime κ π α₁ p :=
  largeHitTime_le_of_forall (one_le_largeHitTime h) fun u A hA ↦
    largeHitTime_spec h u A (hα.trans hA)

/-- `largeHitTime` is monotone in the hitting-probability threshold $p$ whenever the larger
probability threshold is attainable. -/
theorem largeHitTime_mono_right {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
    {α p₁ p₂ : ℝ} (hp : p₁ ≤ p₂)
    (h : {t : ℕ | 1 ≤ t ∧ ∀ (u : S) (A : Set S), α ≤ π.real A →
      p₂ ≤ (markovChainLaw (Measure.dirac u) κ).real
        {w | MeasureTheory.hittingAfter (fun n w ↦ w n) A 0 w ≤ (t : WithTop ℕ)}}.Nonempty) :
    largeHitTime κ π α p₁ ≤ largeHitTime κ π α p₂ :=
  largeHitTime_le_of_forall (one_le_largeHitTime h) fun u A hA ↦
    hp.trans (largeHitTime_spec h u A hA)

/-- Infimum over sets $A$ with $\pi_{\mathbb{R}}(A) \ge \alpha$ and boundary-supported starting
probability measures $\mu$ of the expected $k$-walk subset cover time of $A$. -/
noncomputable def largeCoverTime (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S)
    (α : ℝ) (boundary : Set S → Set S) (k : ℕ) : ℝ≥0∞ :=
  ⨅ (A : Set S) (_ : α ≤ π.real A) (μ : Measure S)
    (_ : IsProbabilityMeasure μ) (_ : μ (boundary A)ᶜ = 0),
    κ.meanMultiSetCoverTime A (fun _ : Fin k ↦ μ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.Kernel.largeCoverTime`. -/
theorem largeCoverTime_def (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S)
    (α : ℝ) (boundary : Set S → Set S) (k : ℕ) :
    largeCoverTime κ π α boundary k =
      ⨅ (A : Set S) (_ : α ≤ π.real A) (μ : Measure S)
        (_ : IsProbabilityMeasure μ) (_ : μ (boundary A)ᶜ = 0),
        κ.meanMultiSetCoverTime A (fun _ : Fin k ↦ μ) := by
  rfl

/-- Standard large-set $k$-walk cover time at mass threshold $\alpha = 1 / 4$. -/
noncomputable def stdLargeCoverTime (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S)
    (boundary : Set S → Set S) (k : ℕ) : ℝ≥0∞ :=
  largeCoverTime κ π (1 / 4) boundary k

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.Kernel.stdLargeCoverTime`. -/
theorem stdLargeCoverTime_def (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S)
    (boundary : Set S → Set S) (k : ℕ) :
    stdLargeCoverTime κ π boundary k = largeCoverTime κ π (1 / 4) boundary k := by
  rfl

/-- `largeCoverTime` is bounded above by the expected $k$-walk cover time of any set $A$ with
$\pi_{\mathbb{R}}(A) \ge \alpha$ started i.i.d. from a probability measure supported on
`boundary A`. -/
theorem largeCoverTime_le (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S)
    (α : ℝ) (boundary : Set S → Set S) (k : ℕ) {A : Set S} (hA : α ≤ π.real A)
    (μ : Measure S) [hμ : IsProbabilityMeasure μ] (hsupp : μ (boundary A)ᶜ = 0) :
    largeCoverTime κ π α boundary k ≤ κ.meanMultiSetCoverTime A (fun _ : Fin k ↦ μ) := by
  rw [largeCoverTime_def]
  exact iInf_le_of_le A (iInf_le_of_le hA (iInf_le_of_le μ
    (iInf_le_of_le hμ (iInf_le_of_le hsupp le_rfl))))

/-- Universal characterization of lower bounds on `largeCoverTime`. -/
theorem le_largeCoverTime_iff (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S)
    (α : ℝ) (boundary : Set S → Set S) (k : ℕ) {c : ℝ≥0∞} :
    c ≤ largeCoverTime κ π α boundary k ↔
      ∀ (A : Set S), α ≤ π.real A → ∀ (μ : Measure S) (_ : IsProbabilityMeasure μ),
        μ (boundary A)ᶜ = 0 → c ≤ κ.meanMultiSetCoverTime A (fun _ : Fin k ↦ μ) := by
  rw [largeCoverTime_def]
  simp only [le_iInf_iff]

/-- Adding an independent walk does not increase `largeCoverTime`. -/
theorem largeCoverTime_succ_le [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (π : Measure S) (α : ℝ) (boundary : Set S → Set S) (k : ℕ) :
    largeCoverTime κ π α boundary (k + 1) ≤ largeCoverTime κ π α boundary k := by
  rw [le_largeCoverTime_iff]
  intro A hA μ hμ hsupp
  have : ∀ _ : Fin (k + 1), IsProbabilityMeasure μ := fun _ ↦ hμ
  exact (largeCoverTime_le κ π α boundary (k + 1) hA μ hsupp).trans
    (κ.meanMultiSetCoverTime_castSucc_le A (fun _ : Fin (k + 1) ↦ μ))

/-- `largeCoverTime` is antitone in the number of independent walks $k$. -/
theorem largeCoverTime_antitone [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (π : Measure S) (α : ℝ) (boundary : Set S → Set S) :
    Antitone (largeCoverTime κ π α boundary) :=
  antitone_nat_of_succ_le (largeCoverTime_succ_le κ π α boundary)

/-- Enlarging the allowed boundary sets decreases `largeCoverTime`. -/
theorem largeCoverTime_anti_boundary (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S)
    (α : ℝ) {b₁ b₂ : Set S → Set S} (hb : ∀ A : Set S, b₁ A ⊆ b₂ A) (k : ℕ) :
    largeCoverTime κ π α b₂ k ≤ largeCoverTime κ π α b₁ k := by
  rw [le_largeCoverTime_iff]
  intro A hA μ hμ hsupp
  have hsupp₂ : μ (b₂ A)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr (hb A)) hsupp
  exact largeCoverTime_le κ π α b₂ k hA μ hsupp₂

/-- Increasing the mass threshold $\alpha$ shrinks the family of admissible sets and therefore
increases `largeCoverTime`. -/
theorem largeCoverTime_mono_threshold (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S)
    {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (boundary : Set S → Set S) (k : ℕ) :
    largeCoverTime κ π α₁ boundary k ≤ largeCoverTime κ π α₂ boundary k := by
  rw [le_largeCoverTime_iff]
  intro A hA μ hμ hsupp
  exact largeCoverTime_le κ π α₁ boundary k (hα.trans hA) μ hsupp

end LargeSetTimes

end PaperLib.ProbabilityTheory.Kernel
