module

public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Relative Entropy for σ-Finite References, ERM-RER Objectives, and Minimizers

This module defines the $\sigma$-finite relative entropy functional
`PaperLib.InformationTheory.sigmaFiniteKL`, the empirical risk minimization with relative entropy
regularization (ERM-RER) objective `PaperLib.InformationTheory.ermRerObj`, and the unconstrained
and Kullback–Leibler ball minimizer predicates `PaperLib.InformationTheory.IsErmRerMinimizer` and
`PaperLib.InformationTheory.IsKLBallMinimizer`.

Unlike Mathlib's `_root_.InformationTheory.klDiv`—which adds the total-mass correction
$Q(\Omega) - P(\Omega)$ (evaluating to $0 - 1 = -1$ via `ENNReal.toReal` when $Q$ is
infinite)—the functional `PaperLib.InformationTheory.sigmaFiniteKL` directly evaluates
$\int \log \frac{dP}{dQ}\,dP$ in `WithTop ℝ` whenever $P \ll Q$ and `MeasureTheory.llr P Q`
is $P$-integrable, returning `⊤` otherwise. For probability measures $P$ and $Q$,
`PaperLib.InformationTheory.sigmaFiniteKL` is nonnegative and matches
`_root_.InformationTheory.klDiv` whenever either is finite.

## Main definitions

- `PaperLib.InformationTheory.sigmaFiniteKL`: `WithTop ℝ`-valued relative entropy $D(P \Vert Q)$
  valid for $\sigma$-finite (possibly infinite) reference measures $Q$.
- `PaperLib.InformationTheory.ermRerObj`: `WithTop ℝ`-valued ERM-RER objective
  $\int L\,dP + \lambda D(P \Vert Q)$, returning `⊤` unless $L \in L^1(P)$, $P \ll Q$, and
  $\mathrm{llr}(P, Q) \in L^1(P)$.
- `PaperLib.InformationTheory.IsErmRerMinimizer`: minimizer predicate over probability measures
  for `PaperLib.InformationTheory.ermRerObj`.
- `PaperLib.InformationTheory.IsKLBallMinimizer`: minimizer predicate over probability measures in
  the relative-entropy ball $\{P : D(P \Vert Q) \le \gamma\}$ for expected loss $\int L\,dP$.

## Main results

- `PaperLib.InformationTheory.sigmaFiniteKL_eq_top_iff`,
  `PaperLib.InformationTheory.sigmaFiniteKL_le_coe_iff`,
  `PaperLib.InformationTheory.sigmaFiniteKL_self`,
  `PaperLib.InformationTheory.zero_le_sigmaFiniteKL`,
  `PaperLib.InformationTheory.sigmaFiniteKL_eq_toReal_klDiv`: finiteness, sublevel, self/zero
  evaluation, nonnegativity, and probability bridges to `_root_.InformationTheory.klDiv`.
- `PaperLib.InformationTheory.ermRerObj_eq_top_iff`,
  `PaperLib.InformationTheory.ermRerObj_ne_top_iff_sigmaFiniteKL`,
  `PaperLib.InformationTheory.ermRerObj_le_coe_iff`: finiteness and sublevel API for the
  ERM-RER objective.
- `PaperLib.InformationTheory.IsErmRerMinimizer.isProbabilityMeasure`,
  `PaperLib.InformationTheory.IsErmRerMinimizer.integrable_loss`,
  `PaperLib.InformationTheory.IsErmRerMinimizer.ac`,
  `PaperLib.InformationTheory.IsErmRerMinimizer.integrable_llr`,
  `PaperLib.InformationTheory.IsErmRerMinimizer.le`,
  `PaperLib.InformationTheory.IsKLBallMinimizer.isProbabilityMeasure`,
  `PaperLib.InformationTheory.IsKLBallMinimizer.integrable_loss`,
  `PaperLib.InformationTheory.IsKLBallMinimizer.sigmaFiniteKL_le`,
  `PaperLib.InformationTheory.IsKLBallMinimizer.le`: projection and optimality API for
  minimizers.

## References

- Imre Csiszár, *I-Divergence Geometry of Probability Distributions and Minimization Problems*,
  Ann. Probab. 3 (1975), no. 1, 146–158, doi:10.1214/aop/1176996454.
- Monroe D. Donsker and S. R. S. Varadhan, *Asymptotic evaluation of certain Markov process
  expectations for large time, II*, Comm. Pure Appl. Math. 28 (1975), 279–301,
  doi:10.1002/cpa.3160280206.
- Paul Dupuis and Richard S. Ellis, *A Weak Convergence Approach to the Theory of Large
  Deviations*, Wiley, 1997, doi:10.1002/9781118165904.
-/

public section

open MeasureTheory
open _root_.InformationTheory

namespace PaperLib.InformationTheory

section SigmaFiniteKL

variable {α : Type*} [MeasurableSpace α]

/-- Relative entropy $D(P \Vert Q) = \int \log \frac{dP}{dQ}\,dP$ valued in `WithTop ℝ`,
returning `⊤` when $P$ is not absolutely continuous with respect to $Q$ or
`MeasureTheory.llr P Q` fails to be $P$-integrable. Unlike `_root_.InformationTheory.klDiv`, this
requires no mass-correction term and remains faithful when $Q$ is $\sigma$-finite with infinite
total mass. -/
@[expose] noncomputable def sigmaFiniteKL (P Q : Measure α) : WithTop ℝ :=
  @ite (WithTop ℝ) (P ≪ Q ∧ Integrable (MeasureTheory.llr P Q) P) (Classical.propDecidable _)
    ((∫ x, MeasureTheory.llr P Q x ∂P : ℝ) : WithTop ℝ) ⊤

/-- Defining formula for `PaperLib.InformationTheory.sigmaFiniteKL`. -/
theorem sigmaFiniteKL_def (P Q : Measure α) :
    sigmaFiniteKL P Q =
      @ite (WithTop ℝ) (P ≪ Q ∧ Integrable (MeasureTheory.llr P Q) P) (Classical.propDecidable _)
        ((∫ x, MeasureTheory.llr P Q x ∂P : ℝ) : WithTop ℝ) ⊤ :=
  rfl

/-- Explicit real-integral value of `PaperLib.InformationTheory.sigmaFiniteKL` when $P \ll Q$ and
`MeasureTheory.llr P Q` is $P$-integrable. -/
theorem sigmaFiniteKL_of_ac_of_integrable {P Q : Measure α}
    (h1 : P ≪ Q) (h2 : Integrable (MeasureTheory.llr P Q) P) :
    sigmaFiniteKL P Q = ((∫ x, MeasureTheory.llr P Q x ∂P : ℝ) : WithTop ℝ) :=
  ite_eq_left ⟨h1, h2⟩

/-- When $P$ is not absolutely continuous with respect to $Q$, `sigmaFiniteKL P Q` equals
`⊤`. -/
@[simp, grind =]
theorem sigmaFiniteKL_of_not_ac {P Q : Measure α} (h : ¬ P ≪ Q) :
    sigmaFiniteKL P Q = ⊤ :=
  ite_eq_right (not_and_of_not_left _ h)

/-- When `MeasureTheory.llr P Q` is not $P$-integrable, `sigmaFiniteKL P Q` equals `⊤`. -/
@[simp, grind =]
theorem sigmaFiniteKL_of_not_integrable {P Q : Measure α}
    (h : ¬ Integrable (MeasureTheory.llr P Q) P) :
    sigmaFiniteKL P Q = ⊤ :=
  ite_eq_right (not_and_of_not_right _ h)

/-- `sigmaFiniteKL P Q` equals `⊤` if and only if either $P \not\ll Q$ or
`MeasureTheory.llr P Q` is not $P$-integrable. -/
theorem sigmaFiniteKL_eq_top_iff {P Q : Measure α} :
    sigmaFiniteKL P Q = ⊤ ↔ ¬ (P ≪ Q ∧ Integrable (MeasureTheory.llr P Q) P) := by
  by_cases h : P ≪ Q ∧ Integrable (MeasureTheory.llr P Q) P
  · rw [sigmaFiniteKL_of_ac_of_integrable h.1 h.2]
    exact iff_of_false WithTop.coe_ne_top (not_not.mpr h)
  · rw [sigmaFiniteKL_def, ite_eq_right h]
    exact iff_of_true rfl h

/-- `sigmaFiniteKL P Q` is finite if and only if $P \ll Q$ and `MeasureTheory.llr P Q` is
$P$-integrable. -/
theorem sigmaFiniteKL_ne_top_iff {P Q : Measure α} :
    sigmaFiniteKL P Q ≠ ⊤ ↔ P ≪ Q ∧ Integrable (MeasureTheory.llr P Q) P := by
  simp [ne_eq, sigmaFiniteKL_eq_top_iff]

/-- The relative entropy of a $\sigma$-finite measure with respect to itself vanishes. -/
@[simp, grind =]
theorem sigmaFiniteKL_self (P : Measure α) [SigmaFinite P] :
    sigmaFiniteKL P P = 0 := by
  have hllr := llr_self P
  have hint : Integrable (llr P P) P := (integrable_congr hllr).mpr (integrable_zero _ _ P)
  rw [sigmaFiniteKL_of_ac_of_integrable Measure.AbsolutelyContinuous.rfl hint]
  simp [integral_congr_ae hllr]

/-- Any nonzero measure has infinite `sigmaFiniteKL` divergence relative to the zero measure. -/
@[simp, grind =]
theorem sigmaFiniteKL_zero_right {P : Measure α} [NeZero P] :
    sigmaFiniteKL P 0 = ⊤ :=
  sigmaFiniteKL_of_not_ac (Measure.absolutelyContinuous_zero_iff.mp.mt (NeZero.ne _))

/-- Characterization of `sigmaFiniteKL P Q = γ` for a real number $\gamma$. -/
theorem sigmaFiniteKL_eq_coe_iff {P Q : Measure α} {γ : ℝ} :
    sigmaFiniteKL P Q = (γ : WithTop ℝ) ↔
      P ≪ Q ∧ Integrable (MeasureTheory.llr P Q) P ∧
        ∫ x, MeasureTheory.llr P Q x ∂P = γ := by
  by_cases h : P ≪ Q ∧ Integrable (MeasureTheory.llr P Q) P
  · rw [sigmaFiniteKL_of_ac_of_integrable h.1 h.2, WithTop.coe_eq_coe]
    exact ⟨fun heq ↦ ⟨h.1, h.2, heq⟩, fun ⟨_, _, heq⟩ ↦ heq⟩
  · rw [sigmaFiniteKL_eq_top_iff.mpr h]
    exact iff_of_false WithTop.top_ne_coe fun ⟨h1, h2, _⟩ ↦ h ⟨h1, h2⟩

/-- Characterization of the relative-entropy sublevel condition `sigmaFiniteKL P Q ≤ γ` for a
real number $\gamma$. -/
theorem sigmaFiniteKL_le_coe_iff {P Q : Measure α} {γ : ℝ} :
    sigmaFiniteKL P Q ≤ (γ : WithTop ℝ) ↔
      P ≪ Q ∧ Integrable (MeasureTheory.llr P Q) P ∧
        ∫ x, MeasureTheory.llr P Q x ∂P ≤ γ := by
  by_cases h : P ≪ Q ∧ Integrable (MeasureTheory.llr P Q) P
  · rw [sigmaFiniteKL_of_ac_of_integrable h.1 h.2, WithTop.coe_le_coe]
    exact ⟨fun hle ↦ ⟨h.1, h.2, hle⟩, fun ⟨_, _, hle⟩ ↦ hle⟩
  · rw [sigmaFiniteKL_eq_top_iff.mpr h]
    exact iff_of_false (by simp) fun ⟨h1, h2, _⟩ ↦ h ⟨h1, h2⟩

/-- For probability measures with finite `klDiv P Q`, `sigmaFiniteKL P Q` agrees with
`(klDiv P Q).toReal`. -/
theorem sigmaFiniteKL_eq_toReal_klDiv {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : klDiv P Q ≠ ⊤) :
    sigmaFiniteKL P Q = ((klDiv P Q).toReal : WithTop ℝ) := by
  obtain ⟨hPQ, hint⟩ := klDiv_ne_top_iff.mp h
  rw [sigmaFiniteKL_of_ac_of_integrable hPQ hint, toReal_klDiv_of_measure_eq hPQ (by simp)]

/-- For arbitrary measures $P$ and $Q$, `sigmaFiniteKL P Q` is `⊤` if and only if
`klDiv P Q` is `⊤`. -/
theorem sigmaFiniteKL_eq_top_iff_klDiv {P Q : Measure α} :
    sigmaFiniteKL P Q = ⊤ ↔ klDiv P Q = ⊤ := by
  rw [sigmaFiniteKL_eq_top_iff, klDiv_eq_top_iff]
  tauto

/-- Gibbs' inequality for `sigmaFiniteKL`: for probability measures $P$ and $Q$,
$0 \le D(P \Vert Q)$. -/
theorem zero_le_sigmaFiniteKL {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (0 : WithTop ℝ) ≤ sigmaFiniteKL P Q := by
  by_cases h : sigmaFiniteKL P Q = ⊤
  · simp [h]
  · have hkl : klDiv P Q ≠ ⊤ := mt sigmaFiniteKL_eq_top_iff_klDiv.mpr h
    rw [sigmaFiniteKL_eq_toReal_klDiv hkl, ← WithTop.coe_zero, WithTop.coe_le_coe]
    exact ENNReal.toReal_nonneg

/-- For probability measures $P$ and $Q$, if `sigmaFiniteKL P Q = γ` for $\gamma \in \mathbb{R}$,
then `klDiv P Q` is finite and `(klDiv P Q).toReal = γ`. -/
theorem sigmaFiniteKL_eq_klDiv {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {γ : ℝ}
    (h : sigmaFiniteKL P Q = (γ : WithTop ℝ)) :
    (klDiv P Q).toReal = γ ∧ klDiv P Q ≠ ⊤ := by
  have hne : sigmaFiniteKL P Q ≠ ⊤ := by simp [h]
  have hkl : klDiv P Q ≠ ⊤ := mt sigmaFiniteKL_eq_top_iff_klDiv.mpr hne
  refine ⟨?_, hkl⟩
  rw [sigmaFiniteKL_eq_toReal_klDiv hkl, WithTop.coe_eq_coe] at h
  exact h

/-- Definiteness of `sigmaFiniteKL` on probability measures: $D(P \Vert Q) = 0$ if and only if
$P = Q$. -/
theorem sigmaFiniteKL_eq_zero_iff {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    sigmaFiniteKL P Q = 0 ↔ P = Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sigmaFiniteKL_self P⟩
  obtain ⟨htr, hne⟩ := sigmaFiniteKL_eq_klDiv (γ := 0) (by simpa using h)
  have hkl : klDiv P Q = 0 := ((ENNReal.toReal_eq_zero_iff _).mp htr).resolve_right hne
  exact klDiv_eq_zero_iff.mp hkl

end SigmaFiniteKL

section ErmRerObj

variable {α : Type*} [MeasurableSpace α]

/-- The empirical risk minimization with relative entropy regularization (ERM-RER) objective
$\int L\,dP + \lambda D(P \Vert Q)$ valued in `WithTop ℝ`, returning `⊤` unless $L \in L^1(P)$,
$P \ll Q$, and `MeasureTheory.llr P Q` is $P$-integrable. -/
@[expose] noncomputable def ermRerObj (Q : Measure α) (lam : ℝ) (L : α → ℝ) (P : Measure α) :
    WithTop ℝ :=
  @ite (WithTop ℝ) (Integrable L P ∧ P ≪ Q ∧ Integrable (MeasureTheory.llr P Q) P)
    (Classical.propDecidable _)
    ((∫ x, L x ∂P + lam * ∫ x, MeasureTheory.llr P Q x ∂P : ℝ) : WithTop ℝ) ⊤

/-- Defining formula for `PaperLib.InformationTheory.ermRerObj`. -/
theorem ermRerObj_def (Q : Measure α) (lam : ℝ) (L : α → ℝ) (P : Measure α) :
    ermRerObj Q lam L P =
      @ite (WithTop ℝ) (Integrable L P ∧ P ≪ Q ∧ Integrable (MeasureTheory.llr P Q) P)
        (Classical.propDecidable _)
        ((∫ x, L x ∂P + lam * ∫ x, MeasureTheory.llr P Q x ∂P : ℝ) : WithTop ℝ) ⊤ :=
  rfl

/-- Explicit real-integral value of `PaperLib.InformationTheory.ermRerObj` under loss integrability,
absolute continuity $P \ll Q$, and integrability of `MeasureTheory.llr P Q`. -/
theorem ermRerObj_of_integrable {Q : Measure α} {lam : ℝ} {L : α → ℝ} {P : Measure α}
    (hL : Integrable L P) (hac : P ≪ Q) (hllr : Integrable (MeasureTheory.llr P Q) P) :
    ermRerObj Q lam L P =
      ((∫ x, L x ∂P + lam * ∫ x, MeasureTheory.llr P Q x ∂P : ℝ) : WithTop ℝ) :=
  ite_eq_left ⟨hL, hac, hllr⟩

/-- When $L$ is not $P$-integrable, `ermRerObj Q lam L P` equals `⊤`. -/
@[simp, grind =]
theorem ermRerObj_of_not_integrable_loss {Q : Measure α} {lam : ℝ} {L : α → ℝ} {P : Measure α}
    (hL : ¬ Integrable L P) :
    ermRerObj Q lam L P = ⊤ :=
  ite_eq_right (not_and_of_not_left _ hL)

/-- When $P$ is not absolutely continuous with respect to $Q$, `ermRerObj Q lam L P` equals
`⊤`. -/
@[simp, grind =]
theorem ermRerObj_of_not_ac {Q : Measure α} {lam : ℝ} {L : α → ℝ} {P : Measure α}
    (hac : ¬ P ≪ Q) :
    ermRerObj Q lam L P = ⊤ :=
  ite_eq_right fun h ↦ hac h.2.1

/-- When `MeasureTheory.llr P Q` is not $P$-integrable, `ermRerObj Q lam L P` equals `⊤`. -/
@[simp, grind =]
theorem ermRerObj_of_not_integrable_llr {Q : Measure α} {lam : ℝ} {L : α → ℝ} {P : Measure α}
    (hllr : ¬ Integrable (MeasureTheory.llr P Q) P) :
    ermRerObj Q lam L P = ⊤ :=
  ite_eq_right fun h ↦ hllr h.2.2

/-- `ermRerObj Q lam L P` equals `⊤` if and only if the joint regularity condition
$L \in L^1(P) \wedge P \ll Q \wedge \mathrm{llr}(P, Q) \in L^1(P)$ fails. -/
theorem ermRerObj_eq_top_iff {Q : Measure α} {lam : ℝ} {L : α → ℝ} {P : Measure α} :
    ermRerObj Q lam L P = ⊤ ↔
      ¬ (Integrable L P ∧ P ≪ Q ∧ Integrable (MeasureTheory.llr P Q) P) := by
  by_cases h : Integrable L P ∧ P ≪ Q ∧ Integrable (MeasureTheory.llr P Q) P
  · rw [ermRerObj_of_integrable h.1 h.2.1 h.2.2]
    exact iff_of_false WithTop.coe_ne_top (not_not.mpr h)
  · rw [ermRerObj_def, ite_eq_right h]
    exact iff_of_true rfl h

/-- `ermRerObj Q lam L P` is finite if and only if $L \in L^1(P)$, $P \ll Q$, and
`MeasureTheory.llr P Q` is $P$-integrable. -/
theorem ermRerObj_ne_top_iff {Q : Measure α} {lam : ℝ} {L : α → ℝ} {P : Measure α} :
    ermRerObj Q lam L P ≠ ⊤ ↔
      Integrable L P ∧ P ≪ Q ∧ Integrable (MeasureTheory.llr P Q) P := by
  simp [ne_eq, ermRerObj_eq_top_iff]

/-- `ermRerObj Q lam L P` is finite if and only if $L \in L^1(P)$ and `sigmaFiniteKL P Q` is
finite. -/
theorem ermRerObj_ne_top_iff_sigmaFiniteKL {Q : Measure α} {lam : ℝ} {L : α → ℝ}
    {P : Measure α} :
    ermRerObj Q lam L P ≠ ⊤ ↔ Integrable L P ∧ sigmaFiniteKL P Q ≠ ⊤ := by
  simp [ermRerObj_ne_top_iff, sigmaFiniteKL_ne_top_iff]

/-- Characterization of `ermRerObj Q lam L P = r` for a real number $r$. -/
theorem ermRerObj_eq_coe_iff {Q : Measure α} {lam : ℝ} {L : α → ℝ} {P : Measure α} {r : ℝ} :
    ermRerObj Q lam L P = (r : WithTop ℝ) ↔
      Integrable L P ∧ P ≪ Q ∧ Integrable (MeasureTheory.llr P Q) P ∧
        ∫ x, L x ∂P + lam * ∫ x, MeasureTheory.llr P Q x ∂P = r := by
  by_cases h : Integrable L P ∧ P ≪ Q ∧ Integrable (MeasureTheory.llr P Q) P
  · rw [ermRerObj_of_integrable h.1 h.2.1 h.2.2, WithTop.coe_eq_coe]
    exact ⟨fun heq ↦ ⟨h.1, h.2.1, h.2.2, heq⟩, fun ⟨_, _, _, heq⟩ ↦ heq⟩
  · rw [ermRerObj_eq_top_iff.mpr h]
    exact iff_of_false WithTop.top_ne_coe fun ⟨h1, h2, h3, _⟩ ↦ h ⟨h1, h2, h3⟩

/-- Characterization of the sublevel condition `ermRerObj Q lam L P ≤ r` for a real number
$r$. -/
theorem ermRerObj_le_coe_iff {Q : Measure α} {lam : ℝ} {L : α → ℝ} {P : Measure α} {r : ℝ} :
    ermRerObj Q lam L P ≤ (r : WithTop ℝ) ↔
      Integrable L P ∧ P ≪ Q ∧ Integrable (MeasureTheory.llr P Q) P ∧
        ∫ x, L x ∂P + lam * ∫ x, MeasureTheory.llr P Q x ∂P ≤ r := by
  by_cases h : Integrable L P ∧ P ≪ Q ∧ Integrable (MeasureTheory.llr P Q) P
  · rw [ermRerObj_of_integrable h.1 h.2.1 h.2.2, WithTop.coe_le_coe]
    exact ⟨fun hle ↦ ⟨h.1, h.2.1, h.2.2, hle⟩, fun ⟨_, _, _, hle⟩ ↦ hle⟩
  · rw [ermRerObj_eq_top_iff.mpr h]
    exact iff_of_false (by simp) fun ⟨h1, h2, h3, _⟩ ↦ h ⟨h1, h2, h3⟩

end ErmRerObj

section Minimizers

variable {α : Type*} [MeasurableSpace α]

/-- A measure $P$ is an **ERM-RER minimizer** for reference measure $Q$, regularization weight
$\lambda$, and loss function $L$ if $P$ is a probability measure with finite `ermRerObj Q lam L P`
minimizing `ermRerObj Q lam L` over all probability measures. -/
@[expose] def IsErmRerMinimizer (Q : Measure α) (lam : ℝ) (L : α → ℝ) (P : Measure α) : Prop :=
  IsProbabilityMeasure P ∧ ermRerObj Q lam L P ≠ ⊤ ∧
    ∀ R : Measure α, IsProbabilityMeasure R → ermRerObj Q lam L P ≤ ermRerObj Q lam L R

/-- Defining characterization of `PaperLib.InformationTheory.IsErmRerMinimizer`. -/
theorem isErmRerMinimizer_def (Q : Measure α) (lam : ℝ) (L : α → ℝ) (P : Measure α) :
    IsErmRerMinimizer Q lam L P ↔
      IsProbabilityMeasure P ∧ ermRerObj Q lam L P ≠ ⊤ ∧
        ∀ R : Measure α, IsProbabilityMeasure R → ermRerObj Q lam L P ≤ ermRerObj Q lam L R :=
  Iff.rfl

/-- Unfolding characterization of `PaperLib.InformationTheory.IsErmRerMinimizer`. -/
theorem isErmRerMinimizer_iff {Q : Measure α} {lam : ℝ} {L : α → ℝ} {P : Measure α} :
    IsErmRerMinimizer Q lam L P ↔
      IsProbabilityMeasure P ∧ ermRerObj Q lam L P ≠ ⊤ ∧
        ∀ R : Measure α, IsProbabilityMeasure R → ermRerObj Q lam L P ≤ ermRerObj Q lam L R :=
  Iff.rfl

/-- Every ERM-RER minimizer is a probability measure. -/
theorem IsErmRerMinimizer.isProbabilityMeasure {Q : Measure α} {lam : ℝ} {L : α → ℝ}
    {P : Measure α} (h : IsErmRerMinimizer Q lam L P) :
    IsProbabilityMeasure P :=
  h.1

/-- The loss function $L$ is integrable against any ERM-RER minimizer. -/
theorem IsErmRerMinimizer.integrable_loss {Q : Measure α} {lam : ℝ} {L : α → ℝ} {P : Measure α}
    (h : IsErmRerMinimizer Q lam L P) :
    Integrable L P :=
  (ermRerObj_ne_top_iff.mp h.2.1).1

/-- Any ERM-RER minimizer is absolutely continuous with respect to the reference measure $Q$. -/
theorem IsErmRerMinimizer.ac {Q : Measure α} {lam : ℝ} {L : α → ℝ} {P : Measure α}
    (h : IsErmRerMinimizer Q lam L P) :
    P ≪ Q :=
  (ermRerObj_ne_top_iff.mp h.2.1).2.1

/-- The log-likelihood ratio `MeasureTheory.llr P Q` is integrable against any ERM-RER
minimizer $P$. -/
theorem IsErmRerMinimizer.integrable_llr {Q : Measure α} {lam : ℝ} {L : α → ℝ} {P : Measure α}
    (h : IsErmRerMinimizer Q lam L P) :
    Integrable (MeasureTheory.llr P Q) P :=
  (ermRerObj_ne_top_iff.mp h.2.1).2.2

/-- An ERM-RER minimizer achieves at most the objective value of any probability measure. -/
theorem IsErmRerMinimizer.le {Q : Measure α} {lam : ℝ} {L : α → ℝ} {P R : Measure α}
    (h : IsErmRerMinimizer Q lam L P) (hR : IsProbabilityMeasure R) :
    ermRerObj Q lam L P ≤ ermRerObj Q lam L R :=
  h.2.2 R hR

/-- A measure $P$ is a **KL-ball minimizer** for reference measure $Q$, radius $\gamma$, and loss
function $L$ if $P$ is a probability measure with $L \in L^1(P)$ and $D(P \Vert Q) \le \gamma$
minimizing expected loss $\int L\,dR$ among all probability measures $R$ with $L \in L^1(R)$ and
$D(R \Vert Q) \le \gamma$. -/
@[expose] def IsKLBallMinimizer (Q : Measure α) (γ : ℝ) (L : α → ℝ) (P : Measure α) : Prop :=
  IsProbabilityMeasure P ∧ Integrable L P ∧ sigmaFiniteKL P Q ≤ (γ : WithTop ℝ) ∧
    ∀ R : Measure α, IsProbabilityMeasure R → Integrable L R →
      sigmaFiniteKL R Q ≤ (γ : WithTop ℝ) → ∫ x, L x ∂P ≤ ∫ x, L x ∂R

/-- Defining characterization of `PaperLib.InformationTheory.IsKLBallMinimizer`. -/
theorem isKLBallMinimizer_def (Q : Measure α) (γ : ℝ) (L : α → ℝ) (P : Measure α) :
    IsKLBallMinimizer Q γ L P ↔
      IsProbabilityMeasure P ∧ Integrable L P ∧ sigmaFiniteKL P Q ≤ (γ : WithTop ℝ) ∧
        ∀ R : Measure α, IsProbabilityMeasure R → Integrable L R →
          sigmaFiniteKL R Q ≤ (γ : WithTop ℝ) → ∫ x, L x ∂P ≤ ∫ x, L x ∂R :=
  Iff.rfl

/-- Unfolding characterization of `PaperLib.InformationTheory.IsKLBallMinimizer`. -/
theorem isKLBallMinimizer_iff {Q : Measure α} {γ : ℝ} {L : α → ℝ} {P : Measure α} :
    IsKLBallMinimizer Q γ L P ↔
      IsProbabilityMeasure P ∧ Integrable L P ∧ sigmaFiniteKL P Q ≤ (γ : WithTop ℝ) ∧
        ∀ R : Measure α, IsProbabilityMeasure R → Integrable L R →
          sigmaFiniteKL R Q ≤ (γ : WithTop ℝ) → ∫ x, L x ∂P ≤ ∫ x, L x ∂R :=
  Iff.rfl

/-- Every KL-ball minimizer is a probability measure. -/
theorem IsKLBallMinimizer.isProbabilityMeasure {Q : Measure α} {γ : ℝ} {L : α → ℝ}
    {P : Measure α} (h : IsKLBallMinimizer Q γ L P) :
    IsProbabilityMeasure P :=
  h.1

/-- The loss function $L$ is integrable against any KL-ball minimizer. -/
theorem IsKLBallMinimizer.integrable_loss {Q : Measure α} {γ : ℝ} {L : α → ℝ} {P : Measure α}
    (h : IsKLBallMinimizer Q γ L P) :
    Integrable L P :=
  h.2.1

/-- Every KL-ball minimizer satisfies the relative-entropy radius constraint
`sigmaFiniteKL P Q ≤ γ`. -/
theorem IsKLBallMinimizer.sigmaFiniteKL_le {Q : Measure α} {γ : ℝ} {L : α → ℝ} {P : Measure α}
    (h : IsKLBallMinimizer Q γ L P) :
    sigmaFiniteKL P Q ≤ (γ : WithTop ℝ) :=
  h.2.2.1

/-- A KL-ball minimizer achieves at most the expected loss of any feasible probability measure. -/
theorem IsKLBallMinimizer.le {Q : Measure α} {γ : ℝ} {L : α → ℝ} {P R : Measure α}
    (h : IsKLBallMinimizer Q γ L P) (hR : IsProbabilityMeasure R) (hLR : Integrable L R)
    (hKL : sigmaFiniteKL R Q ≤ (γ : WithTop ℝ)) :
    ∫ x, L x ∂P ≤ ∫ x, L x ∂R :=
  h.2.2.2 R hR hLR hKL

end Minimizers

end PaperLib.InformationTheory
