/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.EmpiricalProcess.ExcessRisk
public import PaperLib.Probability.EmpiricalProcess.FatShatteringCovering
public import PaperLib.Probability.EmpiricalProcess.FatShatteringDual
public import PaperLib.Probability.EmpiricalProcess.OscillationGeneralization

import PaperLib.Probability.Concentration.Hoeffding
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Agnostic PAC Learnability for Bounded Real-Valued Regression with Squared Loss

Distribution-free sample complexity and characterization of agnostic PAC learnability for
bounded real-valued function classes under squared loss (Bartlett and Long 1995, 1998;
Anthony and Bartlett 1999; Kleer and Simon 2023). All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ProbabilityTheory.IsAgnosticPACLearner`,
  `PaperLib.ProbabilityTheory.IsProperAgnosticPACLearner`,
  `PaperLib.ProbabilityTheory.IsAgnosticPACLearnableOn`,
  `PaperLib.ProbabilityTheory.IsProperlyAgnosticPACLearnableOn`,
  `PaperLib.ProbabilityTheory.IsAgnosticPACLearnable`,
  `PaperLib.ProbabilityTheory.IsProperlyAgnosticPACLearnable` — distribution-free
  $(\varepsilon, \delta)$-agnostic PAC learners (proper and improper) and learnability on
  $[a, b]$ and $[0, 1]$.
* `PaperLib.ProbabilityTheory.clipUnit`, `PaperLib.ProbabilityTheory.clippedSqLoss`,
  `PaperLib.ProbabilityTheory.clippedSqLossClass` — unit-interval clipping and clipped
  squared-loss functional $\tilde{\ell}_h(x, y) = (h(x) - \mathrm{clip}_{[0,1]}(y))^2$.

## Main results

* `PaperLib.ProbabilityTheory.empiricalRademacherComplexity_clippedSqLossClass_le`: one-sided
  empirical Rademacher bound via internal empirical $L_1$ covering and Massart's lemma.
* `PaperLib.ProbabilityTheory.exists_proper_agnosticPACLearner_of_fatShatteringDim_le`,
  `PaperLib.ProbabilityTheory.exists_proper_agnosticPACLearner_Icc_of_fatShatteringDim_le`:
  sample complexity upper bounds on $[0, 1]$ and $[a, b]$ via countable approximate ERM.
* `PaperLib.ProbabilityTheory.exists_measure_sqRisk_excess_ge_of_fatShatteringDim_eq_top`,
  `PaperLib.ProbabilityTheory.not_isAgnosticPACLearnableOn_of_fatShatteringDim_eq_top`: minimax
  distribution-free lower bound excluding improper learners when
  $\mathrm{fat}_\gamma(\mathcal{H}) = \infty$.
* `PaperLib.ProbabilityTheory.isProperlyAgnosticPACLearnableOn_tfae`: six-way equivalence
  between proper/improper agnostic PAC learnability and finiteness of primal and dual
  fat-shattering dimensions at all positive scales.

## References

* P. L. Bartlett and P. M. Long, *More theorems about scale-sensitive dimensions and learning*,
  in Proc. Annual Conference on Computational Learning Theory (COLT), 1995.
* P. L. Bartlett and P. M. Long, *Prediction, learning, uniform convergence, and scale-sensitive
  dimensions*, J. Comput. System Sci. **56** (1998), no. 2, 174–190 (`doi:10.1006/jcss.1997.1557`).
* M. Anthony and P. L. Bartlett, *Neural Network Learning: Theoretical Foundations*, Cambridge
  University Press, 1999 (`doi:10.1017/cbo9780511624216`).
* P. Kleer and H. U. Simon, *Primal and dual combinatorial dimensions*, Discrete Applied
  Mathematics **327** (2023).
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory
  of Independence*, Oxford University Press, 2013 (`doi:10.1093/acprof:oso/9780199535255.001.0001`).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Agnostic PAC Learnability and Clipped Squared Loss -/

section DefsAndClippedLoss

/-- A map $A : (\mathrm{Fin}\,m \to \alpha \times \mathbb{R}) \to \alpha \to \mathbb{R}$ is an
$(\varepsilon, \delta)$-agnostic PAC learner for $\mathcal{H}$ with squared loss on $[a, b]$
if every $A(z)$ is measurable and for every probability measure $P$ on $\alpha \times \mathbb{R}$
with $y \in [a, b]$ $P$-a.s., $z \mapsto \mathcal{E}_P(A(z))$ is $P^{\otimes m}$-a.e. measurable
and achieves $P$-integrable excess risk $\le \varepsilon$ with probability $\ge 1 - \delta$. -/
@[expose] def IsAgnosticPACLearner {α : Type*} [MeasurableSpace α] (a b : ℝ) (ℋ : Set (α → ℝ))
    (ε δ : ℝ) {m : ℕ} (A : (Fin m → α × ℝ) → α → ℝ) : Prop :=
  (∀ z, Measurable (A z)) ∧
    ∀ (P : Measure (α × ℝ)) [IsProbabilityMeasure P],
      (∀ᵐ p ∂P, p.snd ∈ Set.Icc a b) →
        AEMeasurable (fun z : Fin m → α × ℝ ↦ sqRisk P (A z)) (Measure.pi fun _ : Fin m ↦ P) ∧
          1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
            {z : Fin m → α × ℝ |
              Integrable (fun p : α × ℝ ↦ (A z p.fst - p.snd) ^ 2) P ∧
                sqRisk P (A z) ≤ sInf (sqRisk P '' ℋ) + ε}

lemma isAgnosticPACLearner_def {α : Type*} [MeasurableSpace α] (a b : ℝ) (ℋ : Set (α → ℝ))
    (ε δ : ℝ) {m : ℕ} (A : (Fin m → α × ℝ) → α → ℝ) :
    IsAgnosticPACLearner a b ℋ ε δ A = ((∀ z, Measurable (A z)) ∧
      ∀ (P : Measure (α × ℝ)) [IsProbabilityMeasure P], (∀ᵐ p ∂P, p.snd ∈ Set.Icc a b) →
        AEMeasurable (fun z ↦ sqRisk P (A z)) (Measure.pi fun _ : Fin m ↦ P) ∧
          1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
            {z | Integrable (fun p : α × ℝ ↦ (A z p.fst - p.snd) ^ 2) P ∧
              sqRisk P (A z) ≤ sInf (sqRisk P '' ℋ) + ε}) := rfl

theorem isAgnosticPACLearner_iff {α : Type*} [MeasurableSpace α] {a b : ℝ} {ℋ : Set (α → ℝ)}
    {ε δ : ℝ} {m : ℕ} {A : (Fin m → α × ℝ) → α → ℝ} :
    IsAgnosticPACLearner a b ℋ ε δ A ↔ (∀ z, Measurable (A z)) ∧
      ∀ (P : Measure (α × ℝ)) [IsProbabilityMeasure P], (∀ᵐ p ∂P, p.snd ∈ Set.Icc a b) →
        AEMeasurable (fun z ↦ sqRisk P (A z)) (Measure.pi fun _ : Fin m ↦ P) ∧
          1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real
            {z | Integrable (fun p : α × ℝ ↦ (A z p.fst - p.snd) ^ 2) P ∧
              sqRisk P (A z) ≤ sInf (sqRisk P '' ℋ) + ε} := Iff.rfl

/-- An $(\varepsilon, \delta)$-agnostic PAC learner $A$ is proper for $\mathcal{H}$ if
$A(z) \in \mathcal{H}$ for every sample $z$. -/
@[expose] def IsProperAgnosticPACLearner {α : Type*} [MeasurableSpace α] (a b : ℝ) (ℋ : Set (α → ℝ))
    (ε δ : ℝ) {m : ℕ} (A : (Fin m → α × ℝ) → α → ℝ) : Prop :=
  (∀ z, A z ∈ ℋ) ∧ IsAgnosticPACLearner a b ℋ ε δ A

lemma isProperAgnosticPACLearner_def {α : Type*} [MeasurableSpace α] (a b : ℝ) (ℋ : Set (α → ℝ))
    (ε δ : ℝ) {m : ℕ} (A : (Fin m → α × ℝ) → α → ℝ) :
    IsProperAgnosticPACLearner a b ℋ ε δ A =
      ((∀ z, A z ∈ ℋ) ∧ IsAgnosticPACLearner a b ℋ ε δ A) := rfl

theorem isProperAgnosticPACLearner_iff {α : Type*} [MeasurableSpace α] {a b : ℝ} {ℋ : Set (α → ℝ)}
    {ε δ : ℝ} {m : ℕ} {A : (Fin m → α × ℝ) → α → ℝ} :
    IsProperAgnosticPACLearner a b ℋ ε δ A ↔
      (∀ z, A z ∈ ℋ) ∧ IsAgnosticPACLearner a b ℋ ε δ A := Iff.rfl

theorem IsProperAgnosticPACLearner.toIsAgnosticPACLearner {α : Type*} [MeasurableSpace α]
    {a b : ℝ} {ℋ : Set (α → ℝ)} {ε δ : ℝ} {m : ℕ} {A : (Fin m → α × ℝ) → α → ℝ}
    (h : IsProperAgnosticPACLearner a b ℋ ε δ A) : IsAgnosticPACLearner a b ℋ ε δ A := h.right

theorem IsProperAgnosticPACLearner.mem_class {α : Type*} [MeasurableSpace α]
    {a b : ℝ} {ℋ : Set (α → ℝ)} {ε δ : ℝ} {m : ℕ} {A : (Fin m → α × ℝ) → α → ℝ}
    (h : IsProperAgnosticPACLearner a b ℋ ε δ A) (z : Fin m → α × ℝ) : A z ∈ ℋ := h.left z

/-- Agnostic PAC learnability of $\mathcal{H}$ with squared loss on $[a, b]$. -/
@[expose] def IsAgnosticPACLearnableOn {α : Type*} [MeasurableSpace α] (a b : ℝ)
    (ℋ : Set (α → ℝ)) : Prop :=
  ∀ ε > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
    ∃ (m : ℕ) (A : (Fin m → α × ℝ) → α → ℝ), IsAgnosticPACLearner a b ℋ ε δ A

lemma isAgnosticPACLearnableOn_def {α : Type*} [MeasurableSpace α] (a b : ℝ) (ℋ : Set (α → ℝ)) :
    IsAgnosticPACLearnableOn a b ℋ = (∀ ε > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∃ (m : ℕ) (A : (Fin m → α × ℝ) → α → ℝ), IsAgnosticPACLearner a b ℋ ε δ A) := rfl

/-- Proper agnostic PAC learnability of $\mathcal{H}$ with squared loss on $[a, b]$. -/
@[expose] def IsProperlyAgnosticPACLearnableOn {α : Type*} [MeasurableSpace α] (a b : ℝ)
    (ℋ : Set (α → ℝ)) : Prop :=
  ∀ ε > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
    ∃ (m : ℕ) (A : (Fin m → α × ℝ) → α → ℝ), IsProperAgnosticPACLearner a b ℋ ε δ A

lemma isProperlyAgnosticPACLearnableOn_def {α : Type*} [MeasurableSpace α] (a b : ℝ)
    (ℋ : Set (α → ℝ)) :
    IsProperlyAgnosticPACLearnableOn a b ℋ = (∀ ε > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∃ (m : ℕ) (A : (Fin m → α × ℝ) → α → ℝ), IsProperAgnosticPACLearner a b ℋ ε δ A) := rfl

theorem IsProperlyAgnosticPACLearnableOn.toIsAgnosticPACLearnableOn {α : Type*}
    [MeasurableSpace α] {a b : ℝ} {ℋ : Set (α → ℝ)}
    (h : IsProperlyAgnosticPACLearnableOn a b ℋ) : IsAgnosticPACLearnableOn a b ℋ :=
  fun ε hε δ hδ ↦ let ⟨m, A, hA⟩ := h ε hε δ hδ; ⟨m, A, hA.toIsAgnosticPACLearner⟩

/-- Agnostic PAC learnability of $\mathcal{H}$ with squared loss on $[0, 1]$. -/
@[expose] def IsAgnosticPACLearnable {α : Type*} [MeasurableSpace α] (ℋ : Set (α → ℝ)) : Prop :=
  IsAgnosticPACLearnableOn 0 1 ℋ

/-- Proper agnostic PAC learnability of $\mathcal{H}$ with squared loss on $[0, 1]$. -/
@[expose] def IsProperlyAgnosticPACLearnable {α : Type*} [MeasurableSpace α]
    (ℋ : Set (α → ℝ)) : Prop := IsProperlyAgnosticPACLearnableOn 0 1 ℋ

theorem isAgnosticPACLearnable_iff {α : Type*} [MeasurableSpace α] {ℋ : Set (α → ℝ)} :
    IsAgnosticPACLearnable ℋ ↔ IsAgnosticPACLearnableOn 0 1 ℋ := Iff.rfl

theorem isProperlyAgnosticPACLearnable_iff {α : Type*} [MeasurableSpace α] {ℋ : Set (α → ℝ)} :
    IsProperlyAgnosticPACLearnable ℋ ↔ IsProperlyAgnosticPACLearnableOn 0 1 ℋ := Iff.rfl

theorem IsProperlyAgnosticPACLearnable.toIsAgnosticPACLearnable {α : Type*} [MeasurableSpace α]
    {ℋ : Set (α → ℝ)} (h : IsProperlyAgnosticPACLearnable ℋ) : IsAgnosticPACLearnable ℋ :=
  IsProperlyAgnosticPACLearnableOn.toIsAgnosticPACLearnableOn h

/-- Unit-interval clipping map $\mathrm{clip}_{[0, 1]}(y) \coloneqq \max(0, \min(1, y))$. -/
@[expose] def clipUnit (y : ℝ) : ℝ := max 0 (min 1 y)

lemma clipUnit_def (y : ℝ) : clipUnit y = max 0 (min 1 y) := rfl

@[fun_prop] theorem measurable_clipUnit : Measurable clipUnit :=
  measurable_const.max (measurable_const.min measurable_id)

theorem clipUnit_mem_Icc (y : ℝ) : clipUnit y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 y)⟩

theorem clipUnit_eq_self {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) : clipUnit y = y := by
  rw [clipUnit_def, min_eq_right hy.right, max_eq_right hy.left]

/-- Clipped squared-loss functional
$\tilde{\ell}_h(x, y) \coloneqq (h(x) - \mathrm{clip}_{[0, 1]}(y))^2$. -/
@[expose] def clippedSqLoss {α : Type*} (h : α → ℝ) (p : α × ℝ) : ℝ :=
  (h p.fst - clipUnit p.snd) ^ 2

lemma clippedSqLoss_def {α : Type*} (h : α → ℝ) (p : α × ℝ) :
    clippedSqLoss h p = (h p.fst - clipUnit p.snd) ^ 2 := rfl

/-- Clipped squared-loss class
$\widetilde{\mathcal{L}}(\mathcal{H}) \coloneqq \{\tilde{\ell}_h : h \in \mathcal{H}\}$. -/
@[expose] def clippedSqLossClass {α : Type*} (ℋ : Set (α → ℝ)) : Set (α × ℝ → ℝ) :=
  clippedSqLoss '' ℋ

lemma clippedSqLossClass_def {α : Type*} (ℋ : Set (α → ℝ)) :
    clippedSqLossClass ℋ = clippedSqLoss '' ℋ := rfl

theorem mem_clippedSqLossClass_iff {α : Type*} {ℋ : Set (α → ℝ)} {g : α × ℝ → ℝ} :
    g ∈ clippedSqLossClass ℋ ↔ ∃ h ∈ ℋ, clippedSqLoss h = g := Iff.rfl

theorem clippedSqLoss_mem_Icc {α : Type*} {h : α → ℝ} (hbdd : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (p : α × ℝ) : clippedSqLoss h p ∈ Set.Icc (0 : ℝ) 1 := by
  have hx := hbdd p.fst; have hy := clipUnit_mem_Icc p.snd
  have habs : |h p.fst - clipUnit p.snd| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hx.left, hy.right], by linarith [hx.right, hy.left]⟩
  refine ⟨sq_nonneg _, ?_⟩; dsimp only [clippedSqLoss]
  nlinarith [sq_abs (h p.fst - clipUnit p.snd), abs_nonneg (h p.fst - clipUnit p.snd), habs]

@[fun_prop] theorem measurable_clippedSqLoss {α : Type*} [MeasurableSpace α] {h : α → ℝ}
    (hh : Measurable h) : Measurable (clippedSqLoss h) :=
  ((hh.comp measurable_fst).sub (measurable_clipUnit.comp measurable_snd)).pow_const 2

theorem integral_clippedSqLoss_eq_sqRisk {α : Type*} [MeasurableSpace α] {P : Measure (α × ℝ)}
    [IsProbabilityMeasure P] (hPy : ∀ᵐ p ∂P, p.snd ∈ Set.Icc (0 : ℝ) 1) {h : α → ℝ}
    (hhmeas : Measurable h) (hhbdd : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) :
    ((fun p : α × ℝ ↦ (h p.fst - p.snd) ^ 2) =ᵐ[P] clippedSqLoss h) ∧
      Integrable (fun p : α × ℝ ↦ (h p.fst - p.snd) ^ 2) P ∧
      sqRisk P h = ∫ p : α × ℝ, clippedSqLoss h p ∂P ∧ sqRisk P h ∈ Set.Icc (0 : ℝ) 1 := by
  have hae : (fun p : α × ℝ ↦ (h p.fst - p.snd) ^ 2) =ᵐ[P] clippedSqLoss h :=
    hPy.mono fun p hp ↦ by simp only [clippedSqLoss_def, clipUnit_eq_self hp]
  have hint_clip : Integrable (clippedSqLoss h) P :=
    Integrable.of_bound (measurable_clippedSqLoss hhmeas).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (clippedSqLoss_mem_Icc hhbdd p).left]
        exact (clippedSqLoss_mem_Icc hhbdd p).right)
  have heq : sqRisk P h = ∫ p : α × ℝ, clippedSqLoss h p ∂P := integral_congr_ae hae
  have hmem : sqRisk P h ∈ Set.Icc (0 : ℝ) 1 := by
    rw [heq]; refine ⟨integral_nonneg fun p ↦ (clippedSqLoss_mem_Icc hhbdd p).left, ?_⟩
    exact (integral_mono_of_nonneg (ae_of_all _ fun p ↦ (clippedSqLoss_mem_Icc hhbdd p).left)
      (integrable_const 1) (ae_of_all _ fun p ↦ (clippedSqLoss_mem_Icc hhbdd p).right)).trans_eq
      (by simp)
  exact ⟨hae, hint_clip.congr hae.symm, heq, hmem⟩

theorem HasCountablePointwiseDense.clippedSqLossClass {α : Type*} {ℋ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℋ) :
    HasCountablePointwiseDense (PaperLib.ProbabilityTheory.clippedSqLossClass ℋ) := by
  rcases hsep with ⟨ℋ₀, hsub, hcnt, happrox⟩
  refine ⟨clippedSqLoss '' ℋ₀, Set.image_mono hsub, hcnt.image clippedSqLoss, ?_⟩
  rintro g ⟨h, hh, rfl⟩; rcases happrox h hh with ⟨u, hu, hlim⟩
  exact ⟨fun k ↦ clippedSqLoss (u k), fun k ↦ ⟨u k, hu k, rfl⟩,
    fun p ↦ ((hlim p.fst).sub tendsto_const_nhds).pow 2⟩

end DefsAndClippedLoss

/-! ### 2. Empirical Rademacher Bound and Sample Complexity Upper Bounds -/

section UpperBound

private lemma sqRisk_sInf_eq_of_pointwiseDense {α : Type*} [MeasurableSpace α]
    {P : Measure (α × ℝ)} [IsProbabilityMeasure P] (hPy : ∀ᵐ p ∂P, p.snd ∈ Set.Icc (0 : ℝ) 1)
    {ℋ ℋ₀ : Set (α → ℝ)} (hsub : ℋ₀ ⊆ ℋ) (hℋ₀ne : ℋ₀.Nonempty)
    (hmeas : ∀ h ∈ ℋ, Measurable h) (hbdd : ∀ h ∈ ℋ, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (happrox : ∀ h ∈ ℋ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℋ₀) ∧
      ∀ x, Tendsto (fun k ↦ u k x) atTop (𝓝 (h x))) :
    sInf (sqRisk P '' ℋ₀) = sInf (sqRisk P '' ℋ) := by
  have hbdd₀ : BddBelow (sqRisk P '' ℋ₀) := ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ sqRisk_nonneg P _⟩
  have hbddℋ : BddBelow (sqRisk P '' ℋ) := ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ sqRisk_nonneg P _⟩
  refine le_antisymm ?_ (csInf_le_csInf hbddℋ (Set.Nonempty.image _ hℋ₀ne) (Set.image_mono hsub))
  refine le_csInf (Set.Nonempty.image _ (hℋ₀ne.mono hsub)) ?_
  rintro _ ⟨h, hh, rfl⟩
  rcases happrox h hh with ⟨u, hu, hlim⟩
  have hten : Tendsto (fun k ↦ sqRisk P (u k)) atTop (𝓝 (sqRisk P h)) := by
    simp_rw [(integral_clippedSqLoss_eq_sqRisk hPy (hmeas _ (hsub (hu _)))
      (hbdd _ (hsub (hu _)))).right.right.left]
    rw [(integral_clippedSqLoss_eq_sqRisk hPy (hmeas h hh) (hbdd h hh)).right.right.left]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (measurable_clippedSqLoss (hmeas _ (hsub (hu k)))).aestronglyMeasurable)
      (integrable_const 1) (fun k ↦ ae_of_all _ fun p ↦ by
        have hmem := clippedSqLoss_mem_Icc (hbdd _ (hsub (hu k))) p
        rw [Real.norm_of_nonneg hmem.left]; exact hmem.right)
      (ae_of_all _ fun p ↦ ((hlim p.fst).sub tendsto_const_nhds).pow 2)
  exact ge_of_tendsto hten (Eventually.of_forall fun k ↦ csInf_le hbdd₀ ⟨u k, hu k, rfl⟩)

/-- **Empirical Rademacher bound for clipped squared loss**:
$\widehat{\mathfrak{R}}_z(\widetilde{\mathcal{L}}(\mathcal{H}_0))
\le \frac{22}{45}\varepsilon + \sqrt{12 d \ln^2(720 / \varepsilon) / m}$. -/
theorem empiricalRademacherComplexity_clippedSqLossClass_le {α : Type*} {ℋ ℋ₀ : Set (α → ℝ)}
    (hsub : ℋ₀ ⊆ ℋ) (hℋ₀ne : ℋ₀.Nonempty) (hbdd : ∀ h ∈ ℋ, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {d : ℕ}
    (hdim : fatShatteringDim (ε / 9) ℋ ≤ (d : ℕ∞)) {m : ℕ} (hm : 1 ≤ m) (z : Fin m → α × ℝ) :
    empiricalRademacherComplexity (clippedSqLossClass ℋ₀) z ≤
      (22 / 45 : ℝ) * ε + √(12 * (d : ℝ) * (Real.log (720 / ε)) ^ 2 / (m : ℝ)) := by
  classical
  let η : ℝ := 11 / 45 * ε; let γ : ℝ := ε / 9; let x : Fin m → α := fun i ↦ (z i).fst
  have hbdd₀ : ∀ h ∈ ℋ₀, ∀ u, h u ∈ Set.Icc (0 : ℝ) 1 := fun h hh ↦ hbdd h (hsub hh)
  have hcov := internalEmpL1CoveringNumber_le_exp_of_fatShatteringDim
    (by dsimp [η]; linarith : 0 < η) (by dsimp [η]; linarith : η ≤ 1)
    (by dsimp [γ]; linarith : 0 < γ) (by dsimp [η, γ]; linarith)
    hbdd₀ ((fatShatteringDim_mono hsub).trans hdim) x
  rw [show 16 / (η - 2 * γ) = 720 / ε by dsimp [η, γ]; field_simp [hε0.ne']; ring] at hcov
  have hcovNeTop : internalEmpL1CoveringNumber η ℋ₀ x ≠ ⊤ := fun htop ↦ by
    rw [htop] at hcov; simp at hcov
  lift internalEmpL1CoveringNumber η ℋ₀ x to ℕ using hcovNeTop with M₀ hM₀
  have hlt : internalEmpL1CoveringNumber η ℋ₀ x < ((M₀ + 1 : ℕ) : ℕ∞) := by
    rw [← hM₀, Nat.cast_lt]; omega
  rw [internalEmpL1CoveringNumber_def, iInf_lt_iff] at hlt
  rcases hlt with ⟨C, hC⟩; rw [iInf_lt_iff] at hC; rcases hC with ⟨hCcov, hClt⟩
  have hCcardLt : C.card ≤ M₀ := by rw [Nat.cast_lt] at hClt; omega
  have hCcardLe : (C.card : ℝ) ≤ Real.exp (6 * (d : ℝ) * (Real.log (720 / ε)) ^ 2) :=
    ((ENNReal.le_ofReal_iff_toReal_le (ENNReal.natCast_ne_top _) (Real.exp_pos _).le).mp
      ((Nat.cast_le.mpr hCcardLt).trans hcov)).trans_eq' (by simp)
  rcases hℋ₀ne with ⟨h₀, hh₀⟩; rcases hCcov.right h₀ hh₀ with ⟨g₀, hg₀, _⟩
  let LC : Finset (α × ℝ → ℝ) := C.image clippedSqLoss
  have hLCne : LC.Nonempty := ⟨clippedSqLoss g₀, Finset.mem_image_of_mem _ hg₀⟩
  have hDiff : ∀ h ∈ ℋ₀, ∀ g ∈ C, ∀ i : Fin m,
      |clippedSqLoss h (z i) - clippedSqLoss g (z i)| ≤ 2 * |h (x i) - g (x i)| := by
    intro h hh g hgC i
    have hhi := hbdd₀ h hh (x i); have hgi := hbdd₀ g (hCcov.left g hgC) (x i)
    have hyi := clipUnit_mem_Icc (z i).snd
    have hfac : clippedSqLoss h (z i) - clippedSqLoss g (z i) =
        (h (x i) - g (x i)) * (h (x i) + g (x i) - 2 * clipUnit (z i).snd) := by
      simp only [clippedSqLoss_def, x]; ring
    rw [hfac, abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hhi.left, hgi.left, hyi.right],
      by linarith [hhi.right, hgi.right, hyi.left]⟩) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hmNe0 : m ≠ 0 := by omega
  have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hRadSplit : empiricalRademacherComplexity (clippedSqLossClass ℋ₀) z ≤
      2 * η + empiricalRademacherComplexity (LC : Set (α × ℝ → ℝ)) z := by
    let coeff : (Fin m → ℤˣ) → (α × ℝ → ℝ) → ℝ :=
      fun σ q ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ((σ i : ℤ) : ℝ) * q (z i)
    have hPoint : ∀ σ : Fin m → ℤˣ,
        sSup (coeff σ '' clippedSqLossClass ℋ₀) ≤ 2 * η + sSup (coeff σ '' LC) := fun σ ↦ by
      refine csSup_le ((Set.Nonempty.image clippedSqLoss ⟨h₀, hh₀⟩).image _) ?_
      rintro _ ⟨q, ⟨h, hh, rfl⟩, rfl⟩; rcases hCcov.right h hh with ⟨g, hgC, hdist⟩
      have hterm : ∀ i : Fin m, ((σ i : ℤ) : ℝ) * clippedSqLoss h (z i) ≤
          ((σ i : ℤ) : ℝ) * clippedSqLoss g (z i) + 2 * |h (x i) - g (x i)| := fun i ↦ by
        have hsig : |((σ i : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (σ i) with h1 | h1 <;> simp [h1]
        have hle : ((σ i : ℤ) : ℝ) * (clippedSqLoss h (z i) - clippedSqLoss g (z i)) ≤
            |clippedSqLoss h (z i) - clippedSqLoss g (z i)| :=
          (le_abs_self _).trans_eq (by rw [abs_mul, hsig, one_mul])
        linarith [hDiff h hh g hgC i]
      have havg : coeff σ (clippedSqLoss h) ≤ 2 * η + coeff σ (clippedSqLoss g) := by
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
        have hmuls := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hmPos.le)
        rw [mul_add, mul_left_comm (m : ℝ)⁻¹ 2] at hmuls
        have hdistEq : (m : ℝ)⁻¹ * ∑ i : Fin m, |h (x i) - g (x i)| = empLpDist 1 x h g := by
          rw [empLpDist_of_ne_zero hmNe0]; simp
        dsimp [coeff]; linarith [hdistEq ▸ hdist]
      have hgSup := le_csSup ((LC.finite_toSet.image (coeff σ)).bddAbove)
        ⟨clippedSqLoss g, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hgC), rfl⟩
      linarith
    simp only [empiricalRademacherComplexity_def, Fintype.card_fin]
    have hExpLe := Finset.expect_le_expect fun σ (_ : σ ∈ Finset.univ) ↦ hPoint σ
    rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty] at hExpLe
    convert hExpLe
  have hLCbdd : ∀ q ∈ LC, ∀ i : Fin m, |q (z i)| ≤ (1 : ℝ) := fun q hq i ↦ by
    rcases Finset.mem_image.mp hq with ⟨g, hgC, rfl⟩
    have hmem := clippedSqLoss_mem_Icc (hbdd₀ g (hCcov.left g hgC)) (z i)
    rw [abs_of_nonneg hmem.left]; exact hmem.right
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hMassart :=
    empiricalRademacherComplexity_finset_le LC hLCne z (by norm_num : (0 : ℝ) ≤ 1) hLCbdd
  rw [Fintype.card_fin, one_mul] at hMassart
  have hLogLC : Real.log (LC.card : ℝ) ≤ 6 * (d : ℝ) * (Real.log (720 / ε)) ^ 2 :=
    (Real.log_le_log (by exact_mod_cast hLCne.card_pos)
      ((Nat.cast_le.mpr Finset.card_image_le).trans hCcardLe)).trans_eq (Real.log_exp _)
  have hSqrtLe : √(2 * Real.log (LC.card : ℝ) / (m : ℝ)) ≤
      √(12 * (d : ℝ) * (Real.log (720 / ε)) ^ 2 / (m : ℝ)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hmPos.le)
  dsimp only [η] at hRadSplit; linarith

private lemma two_mul_log_div_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < Real.log (2 / δ) :=
  Real.log_pos ((one_lt_div hδ0).mpr (by linarith))

/-- **Bartlett–Long sample complexity upper bound (part (a))**: if $\mathcal{H} \subseteq
[0, 1]^\alpha$ is nonempty, measurable, admits a countable pointwise-dense subclass, and
$\mathrm{fat}_{\varepsilon/9}(\mathcal{H}) \le d$, then any
$m \ge \frac{180^2}{\varepsilon^2}(48 d \ln^2(720 / \varepsilon) + 2 \ln(2 / \delta) + 1)$
admits a proper $(\varepsilon, \delta)$-agnostic PAC learner on $[0, 1]$. -/
theorem exists_proper_agnosticPACLearner_of_fatShatteringDim_le {α : Type*} [MeasurableSpace α]
    {ℋ : Set (α → ℝ)} (hℋne : ℋ.Nonempty) (hℋmeas : ∀ h ∈ ℋ, Measurable h)
    (hℋbdd : ∀ h ∈ ℋ, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) (hℋsep : HasCountablePointwiseDense ℋ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {d m : ℕ} (hdim : fatShatteringDim (ε / 9) ℋ ≤ (d : ℕ∞))
    (hm : 180 ^ 2 / ε ^ 2 * (48 * (d : ℝ) * (Real.log (720 / ε)) ^ 2 +
      2 * Real.log (2 / δ) + 1) ≤ (m : ℝ)) :
    ∃ A : (Fin m → α × ℝ) → α → ℝ, IsProperAgnosticPACLearner 0 1 ℋ ε δ A := by
  classical
  have hmPos : (0 : ℝ) < (m : ℝ) := by
    have := two_mul_log_div_pos hδ0 hδ1
    have : 0 ≤ 48 * (d : ℝ) * (Real.log (720 / ε)) ^ 2 := by positivity
    exact (mul_pos (by positivity) (by linarith)).trans_le hm
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt (by exact_mod_cast hmPos)
  rcases hℋsep with ⟨ℋ₀, hsub, hcnt, happrox⟩
  have hℋ₀ne : ℋ₀.Nonempty :=
    let ⟨h₁, hh₁⟩ := hℋne; let ⟨u, hu, _⟩ := happrox h₁ hh₁; ⟨u 0, hu 0⟩
  rcases hcnt.exists_eq_range hℋ₀ne with ⟨φ, hφ⟩
  have hφ_mem : ∀ j : ℕ, φ j ∈ ℋ := fun j ↦ hsub (hφ ▸ Set.mem_range_self j)
  let empLoss : ℕ → (Fin m → α × ℝ) → ℝ := fun j z ↦ empiricalExpectation z (clippedSqLoss (φ j))
  have hempLoss_bdd : ∀ j z, empLoss j z ∈ Set.Icc (0 : ℝ) 1 := fun j z ↦ by
    have hclip : ∀ i : Fin m, clippedSqLoss (φ j) (z i) ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
      clippedSqLoss_mem_Icc (hℋbdd (φ j) (hφ_mem j)) (z i)
    refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ (hclip i).left), ?_⟩
    calc empLoss j z = (m : ℝ)⁻¹ * ∑ i : Fin m, clippedSqLoss (φ j) (z i) := by
          dsimp [empLoss]; rw [empiricalExpectation_def, Fintype.card_fin]
      _ ≤ (m : ℝ)⁻¹ * ∑ _ : Fin m, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hclip i).right)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hmPos.ne']
  have hempLoss_meas : ∀ j : ℕ, Measurable (empLoss j) := fun j ↦
    measurable_empiricalExpectation (measurable_clippedSqLoss (hℋmeas (φ j) (hφ_mem j)))
  let infEmp : (Fin m → α × ℝ) → ℝ := fun z ↦ ⨅ j : ℕ, empLoss j z
  have hinfEmp_meas : Measurable infEmp := Measurable.iInf hempLoss_meas
  have hBddInf : ∀ z, BddBelow (Set.range fun j ↦ empLoss j z) := fun z ↦
    ⟨0, by rintro _ ⟨j, rfl⟩; exact (hempLoss_bdd j z).left⟩
  have hNearInf : ∀ z, ∃ j : ℕ, empLoss j z ≤ infEmp z + ε / 180 := fun z ↦
    let ⟨j, hj⟩ := (ciInf_lt_iff (hBddInf z)).mp (by linarith : infEmp z < infEmp z + ε / 180)
    ⟨j, hj.le⟩
  let kIdx : (Fin m → α × ℝ) → ℕ := fun z ↦ Nat.find (hNearInf z)
  have hkIdx_spec : ∀ z, empLoss (kIdx z) z ≤ infEmp z + ε / 180 :=
    fun z ↦ Nat.find_spec (hNearInf z)
  have hkIdx_meas : Measurable kIdx := fun s _ ↦ by
    rw [show kIdx ⁻¹' s = ⋃ n ∈ s, kIdx ⁻¹' {n} by ext z; simp]
    refine MeasurableSet.biUnion (Set.to_countable s) fun n _ ↦ ?_
    rw [show kIdx ⁻¹' {n} = {z | empLoss n z ≤ infEmp z + ε / 180} ∩
        ⋂ j < n, {z | infEmp z + ε / 180 < empLoss j z} by
      ext z; simp [kIdx, Nat.find_eq_iff, not_le]]
    exact (measurableSet_le (hempLoss_meas n) (hinfEmp_meas.add measurable_const)).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (hinfEmp_meas.add measurable_const) (hempLoss_meas j))
  let A : (Fin m → α × ℝ) → α → ℝ := fun z ↦ φ (kIdx z)
  refine ⟨A, fun z ↦ hsub (hφ ▸ Set.mem_range_self (kIdx z)), fun z ↦ hℋmeas _ (hφ_mem (kIdx z)),
    fun P hP hPy ↦ ?_⟩
  let μ : Measure (Fin m → α × ℝ) := Measure.pi fun _ : Fin m ↦ P
  refine ⟨((measurable_of_countable (fun j : ℕ ↦ sqRisk P (φ j))).comp hkIdx_meas).aemeasurable, ?_⟩
  have hInfEq := sqRisk_sInf_eq_of_pointwiseDense hPy hsub hℋ₀ne hℋmeas hℋbdd happrox
  have hLtStar : sInf (sqRisk P '' ℋ₀) < sInf (sqRisk P '' ℋ) + ε / 180 := by rw [hInfEq]; linarith
  have hbdd₀ : BddBelow (sqRisk P '' ℋ₀) := ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ sqRisk_nonneg P _⟩
  rcases (csInf_lt_iff hbdd₀ (hℋ₀ne.image _)).mp hLtStar with ⟨_, ⟨hStar, hhStar₀, rfl⟩, hhStarLe⟩
  have hhStar : hStar ∈ ℋ := hsub hhStar₀
  let ℒ₀ : Set (α × ℝ → ℝ) := clippedSqLossClass ℋ₀
  have hℒ₀_cnt : ℒ₀.Countable := hcnt.image clippedSqLoss
  have hℒ₀_meas : ∀ q ∈ ℒ₀, Measurable q := by
    rintro _ ⟨h, hh, rfl⟩; exact measurable_clippedSqLoss (hℋmeas h (hsub hh))
  have hℒ₀_bdd : ∀ q ∈ ℒ₀, ∀ p, |q p| ≤ (1 : ℝ) := by
    rintro _ ⟨h, hh, rfl⟩ p; have hmem := clippedSqLoss_mem_Icc (hℋbdd h (hsub hh)) p
    rw [abs_of_nonneg hmem.left]; exact hmem.right
  have hPopRadLe : populationRademacherComplexity (Fin m) P ℒ₀ ≤
      (22 / 45 : ℝ) * ε + √(12 * (d : ℝ) * (Real.log (720 / ε)) ^ 2 / (m : ℝ)) := by
    rw [populationRademacherComplexity_def]
    exact (integral_mono
      (integrable_empiricalRademacherComplexity_of_bdd P hℒ₀_cnt hℒ₀_meas (by norm_num) hℒ₀_bdd)
      (integrable_const _) fun z ↦ empiricalRademacherComplexity_clippedSqLossClass_le hsub
        hℋ₀ne hℋbdd hε0 hε1 hdim hm1 z).trans_eq (by simp)
  let negℒ₀ : Set (α × ℝ → ℝ) := (-·) '' ℒ₀
  have hnegℒ₀_sep : HasCountablePointwiseDense negℒ₀ :=
    (HasCountablePointwiseDense.of_countable hℒ₀_cnt).neg
  have hnegℒ₀_meas : ∀ q ∈ negℒ₀, Measurable q := by
    rintro _ ⟨q, hq, rfl⟩; exact (hℒ₀_meas q hq).neg
  have hnegℒ₀_bdd : ∀ q ∈ negℒ₀, ∀ p, q p ∈ Set.Icc (-1 : ℝ) 0 := by
    rintro _ ⟨h, ⟨u, hu, rfl⟩, rfl⟩ p
    have hmem := clippedSqLoss_mem_Icc (hℋbdd u (hsub hu)) p
    change -clippedSqLoss u p ∈ Set.Icc (-1 : ℝ) 0
    exact ⟨by linarith [hmem.right], by linarith [hmem.left]⟩
  have hmNeZero : NeZero m := ⟨by omega⟩
  have hOsc := measureReal_empiricalSupExcess_le_two_mul_rad_add_ge_of_mem_Icc (κ := Fin m) P
    hnegℒ₀_sep hnegℒ₀_meas (a := -1) (b := 0) (by norm_num) hnegℒ₀_bdd
    (δ := δ / 2) (by linarith) (by linarith)
  rw [Fintype.card_fin, populationRademacherComplexity_neg,
    show 1 / (δ / 2) = 2 / δ by field_simp, show (0 : ℝ) - (-1 : ℝ) = 1 by ring, one_mul] at hOsc
  let E₁ : Set (Fin m → α × ℝ) := {z | empiricalSupExcess P negℒ₀ z ≤
    2 * populationRademacherComplexity (Fin m) P ℒ₀ + √(Real.log (2 / δ) / (2 * (m : ℝ)))}
  have hE₁ : 1 - δ / 2 ≤ μ.real E₁ := hOsc
  let Z : Fin m → (Fin m → α × ℝ) → ℝ := fun i z ↦ clippedSqLoss hStar (z i)
  let t : ℝ := √(Real.log (2 / δ) / (2 * (m : ℝ)))
  have hHoeff := hoeffding_empiricalMean_ge_le (iIndepFun_pi (μ := fun _ : Fin m ↦ P)
    fun _ ↦ (measurable_clippedSqLoss (hℋmeas hStar hhStar)).aemeasurable)
    (fun i ↦ ((measurable_clippedSqLoss (hℋmeas hStar hhStar)).comp
      (measurable_pi_apply i)).aemeasurable)
    (fun i ↦ ae_of_all _ fun z ↦ clippedSqLoss_mem_Icc (hℋbdd hStar hhStar) (z i))
    (a := 0) (b := 1) (t := t) (by norm_num) (Real.sqrt_nonneg _)
  have hExpZ : ∀ i : Fin m, ∫ z', Z i z' ∂μ = sqRisk P hStar := fun i ↦ by
    have hMap := (measurePreserving_eval (fun _ : Fin m ↦ P) i).map_eq
    have hint := (integral_map (μ := μ) (φ := Function.eval i) (f := clippedSqLoss hStar)
      (measurable_pi_apply i).aemeasurable
      (measurable_clippedSqLoss (hℋmeas hStar hhStar)).aestronglyMeasurable).symm
    rw [hint, hMap, (integral_clippedSqLoss_eq_sqRisk hPy (hℋmeas hStar hhStar)
      (hℋbdd hStar hhStar)).right.right.left]
  have hHoeffTail : μ.real {z | t ≤ empiricalExpectation z (clippedSqLoss hStar) - sqRisk P hStar} ≤
      δ / 2 := by
    rw [show {z | t ≤ empiricalExpectation z (clippedSqLoss hStar) - sqRisk P hStar} =
        {z | t ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, (Z i z - ∫ z', Z i z' ∂μ)} by
      ext z; simp only [Set.mem_ofPred_eq, empiricalExpectation_def, Fintype.card_fin, hExpZ,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub]
      rw [← mul_assoc, inv_mul_cancel₀ hmPos.ne', one_mul]]
    refine hHoeff.trans ?_
    have hArg : -2 * (m : ℝ) * t ^ 2 / (1 - 0) ^ 2 = -Real.log (2 / δ) := by
      dsimp [t]; rw [Real.sq_sqrt (div_nonneg (two_mul_log_div_pos hδ0 hδ1).le (by positivity))]
      field_simp [hmPos.ne']; ring
    rw [hArg, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  let E₂ : Set (Fin m → α × ℝ) :=
    {z | empiricalExpectation z (clippedSqLoss hStar) - sqRisk P hStar ≤ t}
  have hmE₁ : MeasurableSet E₁ := measurableSet_le
    (measurable_empiricalSupExcess_of_pointwiseDense P hnegℒ₀_sep hnegℒ₀_meas (C := 1)
      fun q hq p ↦ by
        rcases hq with ⟨h, hh, rfl⟩; change |-h p| ≤ 1; rw [abs_neg]; exact hℒ₀_bdd h hh p)
    measurable_const
  have hmE₂ : MeasurableSet E₂ := measurableSet_le ((measurable_empiricalExpectation
    (measurable_clippedSqLoss (hℋmeas hStar hhStar))).sub measurable_const) measurable_const
  have hE₂ : 1 - δ / 2 ≤ μ.real E₂ := by
    have hComplLe := (measureReal_mono (fun z hz ↦ by
      simp only [E₂, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz; exact hz.le :
      E₂ᶜ ⊆ {z | t ≤ empiricalExpectation z (clippedSqLoss hStar) - sqRisk P hStar})
      (measure_ne_top μ _)).trans hHoeffTail
    linarith [measureReal_compl (μ := μ) hmE₂, probReal_univ (μ := μ)]
  have hInter : 1 - δ ≤ μ.real (E₁ ∩ E₂) := by
    have hUnion := measureReal_union_le (μ := μ) E₁ᶜ E₂ᶜ; rw [← Set.compl_inter] at hUnion
    linarith [measureReal_compl (μ := μ) hmE₁, measureReal_compl (μ := μ) hmE₂,
      measureReal_compl (μ := μ) (hmE₁.inter hmE₂), probReal_univ (μ := μ)]
  have hGoodSub : E₁ ∩ E₂ ⊆
      {z : Fin m → α × ℝ | Integrable (fun p : α × ℝ ↦ (A z p.fst - p.snd) ^ 2) P ∧
        sqRisk P (A z) ≤ sInf (sqRisk P '' ℋ) + ε} := by
    rintro z ⟨hzE₁, hzE₂⟩
    have hAz_mem : A z ∈ ℋ := hφ_mem (kIdx z)
    have hAz_int := integral_clippedSqLoss_eq_sqRisk hPy (hℋmeas _ hAz_mem) (hℋbdd _ hAz_mem)
    refine ⟨hAz_int.right.left, ?_⟩
    have hSupBd : empiricalSupExcess P negℒ₀ z ≥
        sqRisk P (A z) - empiricalExpectation z (clippedSqLoss (A z)) := by
      have hBddNeg : BddAbove ((fun q ↦ empiricalExpectation z q - ∫ p, q p ∂P) '' negℒ₀) := by
        refine ⟨2, ?_⟩; rintro _ ⟨q, hq, rfl⟩; have hq' := hnegℒ₀_bdd q hq
        have hIntBd : -1 ≤ ∫ p, q p ∂P := (by simp : -1 = ∫ _ : α × ℝ, (-1 : ℝ) ∂P).trans_le
          (integral_mono (integrable_const _) (Integrable.of_bound
            (hnegℒ₀_meas q hq).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
              rw [Real.norm_eq_abs, abs_le]
              exact ⟨(hq' p).left, (hq' p).right.trans (by norm_num)⟩))
            fun p ↦ (hq' p).left)
        have hEmpBd : empiricalExpectation z q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
          (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonpos fun i _ ↦ (hq' (z i)).right)
        linarith
      have hle := le_csSup hBddNeg ⟨-clippedSqLoss (A z),
        ⟨clippedSqLoss (A z), ⟨A z, hφ ▸ Set.mem_range_self (kIdx z), rfl⟩, rfl⟩, rfl⟩
      rw [← empiricalSupExcess_def P negℒ₀ z] at hle
      have hNegEq : empiricalExpectation z (-clippedSqLoss (A z)) -
          ∫ p, (-clippedSqLoss (A z)) p ∂P =
          sqRisk P (A z) - empiricalExpectation z (clippedSqLoss (A z)) := by
        change empiricalExpectation z (fun a ↦ -clippedSqLoss (A z) a) -
            ∫ p, -clippedSqLoss (A z) p ∂P = _
        rw [integral_neg, empiricalExpectation_neg, ← hAz_int.right.right.left]; ring
      linarith
    have hAz_emp : empiricalExpectation z (clippedSqLoss (A z)) ≤
        empiricalExpectation z (clippedSqLoss hStar) + ε / 180 := by
      rcases (Set.mem_range.mp (hφ ▸ hhStar₀)) with ⟨jStar, hjStar⟩
      have hInfLe := ciInf_le (hBddInf z) jStar; have hk := hkIdx_spec z
      dsimp [empLoss] at hInfLe hk; rw [hjStar] at hInfLe; dsimp [A]; linarith
    have hBoundM : 48 * (d : ℝ) * (Real.log (720 / ε)) ^ 2 + 2 * Real.log (2 / δ) + 1 ≤
        (m : ℝ) * (ε / 180) ^ 2 := by
      calc 48 * (d : ℝ) * (Real.log (720 / ε)) ^ 2 + 2 * Real.log (2 / δ) + 1
          = (180 ^ 2 / ε ^ 2 * (48 * (d : ℝ) * (Real.log (720 / ε)) ^ 2 +
              2 * Real.log (2 / δ) + 1)) * (ε / 180) ^ 2 := by field_simp [hε0.ne']
        _ ≤ (m : ℝ) * (ε / 180) ^ 2 := mul_le_mul_of_nonneg_right hm (by positivity)
    have hlogPos : 0 ≤ Real.log (2 / δ) := (two_mul_log_div_pos hδ0 hδ1).le
    have h48Nonneg : 0 ≤ 48 * (d : ℝ) * (Real.log (720 / ε)) ^ 2 := by positivity
    have hSqrt₁ : √(48 * (d : ℝ) * (Real.log (720 / ε)) ^ 2 / (m : ℝ)) ≤ ε / 180 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, (div_le_iff₀ hmPos).mpr (by nlinarith)⟩
    have hSqrt₂ : √(2 * Real.log (2 / δ) / (m : ℝ)) ≤ ε / 180 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, (div_le_iff₀ hmPos).mpr (by nlinarith)⟩
    have h4 : (2 : ℝ) = √4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hTwoRad : 2 * √(12 * (d : ℝ) * (Real.log (720 / ε)) ^ 2 / (m : ℝ)) =
        √(48 * (d : ℝ) * (Real.log (720 / ε)) ^ 2 / (m : ℝ)) := by
      rw [h4, ← Real.sqrt_mul (by norm_num)]; congr 1; ring
    have hTwoT : √(Real.log (2 / δ) / (2 * (m : ℝ))) + t = √(2 * Real.log (2 / δ) / (m : ℝ)) := by
      dsimp [t]; rw [show Real.log (2 / δ) / (2 * (m : ℝ)) = (2 * Real.log (2 / δ) / (m : ℝ)) / 4
        by ring, Real.sqrt_div (by positivity), ← h4]; ring
    have hz1' : empiricalSupExcess P negℒ₀ z ≤ (44 / 45 : ℝ) * ε +
        √(48 * (d : ℝ) * (Real.log (720 / ε)) ^ 2 / (m : ℝ)) +
        √(Real.log (2 / δ) / (2 * (m : ℝ))) := by
      change empiricalSupExcess P negℒ₀ z ≤ 2 * populationRademacherComplexity (Fin m) P ℒ₀ +
        √(Real.log (2 / δ) / (2 * (m : ℝ))) at hzE₁
      linarith [hPopRadLe, hTwoRad]
    have hz2' : empiricalExpectation z (clippedSqLoss hStar) - sqRisk P hStar ≤ t := hzE₂
    linarith [hhStarLe, hSupBd, hAz_emp, hTwoT, hSqrt₁, hSqrt₂]
  exact hInter.trans (measureReal_mono hGoodSub (measure_ne_top μ _))

/-- **Bartlett–Long upper bound (part (b), large accuracy $\varepsilon \ge 1$)**: any constant
learner returning $h_0 \in \mathcal{H}$ at sample size $m = 0$ is a proper $(\varepsilon,
\delta)$-agnostic PAC learner on $[0, 1]$. -/
theorem exists_proper_agnosticPACLearner_of_ge_one {α : Type*} [MeasurableSpace α]
    {ℋ : Set (α → ℝ)} (hℋne : ℋ.Nonempty) (hℋmeas : ∀ h ∈ ℋ, Measurable h)
    (hℋbdd : ∀ h ∈ ℋ, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    {ε δ : ℝ} (hε : 1 ≤ ε) (hδ0 : 0 < δ) :
    ∃ A : (Fin 0 → α × ℝ) → α → ℝ, IsProperAgnosticPACLearner 0 1 ℋ ε δ A := by
  rcases hℋne with ⟨h₀, hh₀⟩
  refine ⟨fun _ ↦ h₀, fun _ ↦ hh₀, fun _ ↦ hℋmeas h₀ hh₀, fun P hP hPy ↦ ⟨aemeasurable_const, ?_⟩⟩
  have hInfo := integral_clippedSqLoss_eq_sqRisk hPy (hℋmeas h₀ hh₀) (hℋbdd h₀ hh₀)
  have hnonneg : 0 ≤ sInf (sqRisk P '' ℋ) :=
    le_csInf ⟨sqRisk P h₀, h₀, hh₀, rfl⟩ fun _ ⟨_, _, h⟩ ↦ h ▸ sqRisk_nonneg P _
  have hGood : {z : Fin 0 → α × ℝ | Integrable (fun p : α × ℝ ↦ (h₀ p.fst - p.snd) ^ 2) P ∧
      sqRisk P h₀ ≤ sInf (sqRisk P '' ℋ) + ε} = Set.univ := by
    ext _; simp only [Set.mem_univ, iff_true]
    exact ⟨hInfo.right.left, by linarith [hInfo.right.right.right.right]⟩
  rw [hGood, probReal_univ]; linarith

/-- **Bartlett–Long upper bound (part (c))**: finiteness of $\mathrm{fat}_\gamma(\mathcal{H})$ at
every scale $\gamma > 0$ implies proper agnostic PAC learnability on $[0, 1]$. -/
theorem isProperlyAgnosticPACLearnable_of_forall_fatShatteringDim_lt_top {α : Type*}
    [MeasurableSpace α] {ℋ : Set (α → ℝ)} (hℋne : ℋ.Nonempty) (hℋmeas : ∀ h ∈ ℋ, Measurable h)
    (hℋbdd : ∀ h ∈ ℋ, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (hℋsep : HasCountablePointwiseDense ℋ) (hdim : ∀ γ > 0, fatShatteringDim γ ℋ < ⊤) :
    IsProperlyAgnosticPACLearnable ℋ := by
  intro ε hε δ hδ
  by_cases hε1 : ε < 1
  · have hfin : fatShatteringDim (ε / 9) ℋ ≠ ⊤ := (hdim (ε / 9) (by linarith)).ne
    lift fatShatteringDim (ε / 9) ℋ to ℕ using hfin with d hd
    let B : ℝ := 180 ^ 2 / ε ^ 2 *
      (48 * (d : ℝ) * (Real.log (720 / ε)) ^ 2 + 2 * Real.log (2 / δ) + 1)
    rcases exists_proper_agnosticPACLearner_of_fatShatteringDim_le hℋne hℋmeas hℋbdd hℋsep
      hε hε1 hδ.left hδ.right (d := d) (m := Nat.ceil B) hd.symm.le (Nat.le_ceil B) with ⟨A, hA⟩
    exact ⟨Nat.ceil B, A, hA⟩
  · push Not at hε1
    rcases exists_proper_agnosticPACLearner_of_ge_one hℋne hℋmeas hℋbdd hε1 hδ.left with ⟨A, hA⟩
    exact ⟨0, A, hA⟩

private lemma pi_map_comp_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) [IsProbabilityMeasure P] {m : ℕ} {Φ : α → β} (hΦ : Measurable Φ) :
    Measure.pi (fun _ : Fin m ↦ P.map Φ) =
      (Measure.pi fun _ : Fin m ↦ P).map (fun (z : Fin m → α) (i : Fin m) ↦ Φ (z i)) := by
  have hcompMeas : Measurable (fun (z : Fin m → α) (i : Fin m) ↦ Φ (z i)) :=
    measurable_pi_iff.mpr fun i ↦ hΦ.comp (measurable_pi_apply i)
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hcompMeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (z : Fin m → α) (i : Fin m) ↦ Φ (z i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i ↦ Φ ⁻¹' s i) := by ext z; simp
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.map_apply hΦ (hs i)).symm

private lemma fatShatteringDim_toUnit_le {α : Type*} {a W γ : ℝ} (hW : 0 < W) (ℋ : Set (α → ℝ)) :
    fatShatteringDim (γ / W) ((fun h x ↦ (h x - a) / W) '' ℋ) ≤ fatShatteringDim γ ℋ := by
  refine fatShatteringDim_le_iff.mpr fun S ⟨r, hr⟩ ↦ le_fatShatteringDim_of_fatShatters
    ⟨fun x ↦ a + W * r x, fun y ↦ ?_⟩
  rcases hr y with ⟨_, ⟨h, hh, rfl⟩, hfx⟩; refine ⟨h, hh, fun x ↦ ?_⟩
  have hmul := mul_le_mul_of_nonneg_left (hfx x) hW.le; rw [mul_div_cancel₀ _ hW.ne'] at hmul
  calc γ ≤ W * (((y x : ℤ) : ℝ) * ((h x.val - a) / W - r x)) := hmul
    _ = ((y x : ℤ) : ℝ) * (h x.val - (a + W * r x)) := by field_simp [hW.ne']; ring

private lemma fatShatteringDim_le_toUnit {α : Type*} {a W γ : ℝ} (hW : 0 < W) (ℋ : Set (α → ℝ)) :
    fatShatteringDim γ ℋ ≤ fatShatteringDim (γ / W) ((fun h x ↦ (h x - a) / W) '' ℋ) := by
  refine fatShatteringDim_le_iff.mpr fun S ⟨r, hr⟩ ↦ le_fatShatteringDim_of_fatShatters
    ⟨fun x ↦ (r x - a) / W, fun y ↦ ?_⟩
  rcases hr y with ⟨h, hh, hfx⟩; refine ⟨fun x ↦ (h x - a) / W, ⟨h, hh, rfl⟩, fun x ↦ ?_⟩
  calc γ / W ≤ ((y x : ℤ) : ℝ) * (h x.val - r x) / W := div_le_div_of_nonneg_right (hfx x) hW.le
    _ = ((y x : ℤ) : ℝ) * ((h x.val - a) / W - (r x - a) / W) := by field_simp [hW.ne']; ring

private lemma sqRisk_affine_unit {α : Type*} [MeasurableSpace α] {a W : ℝ} (hW : 0 < W)
    (P : Measure (α × ℝ)) [IsProbabilityMeasure P] {h : α → ℝ} (hhmeas : Measurable h)
    (hhbdd : ∀ x, h x ∈ Set.Icc a (a + W)) (hPy : ∀ᵐ p ∂P, p.snd ∈ Set.Icc a (a + W)) :
    let Φ : α × ℝ → α × ℝ := fun p ↦ (p.fst, (p.snd - a) / W)
    let hU : α → ℝ := fun x ↦ (h x - a) / W
    Integrable (fun p : α × ℝ ↦ (h p.fst - p.snd) ^ 2) P ∧
      sqRisk P h = W ^ 2 * sqRisk (P.map Φ) hU := by
  intro Φ hU
  have hΦmeas : Measurable Φ :=
    measurable_fst.prodMk ((measurable_snd.sub measurable_const).div_const W)
  have hhUmeas : Measurable hU := (hhmeas.sub measurable_const).div_const W
  have hhUbdd : ∀ x, hU x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ ⟨div_nonneg
    (by linarith [(hhbdd x).left]) hW.le, (div_le_one hW).mpr (by linarith [(hhbdd x).right])⟩
  have hPmapY : ∀ᵐ p ∂(P.map Φ), p.snd ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_map_iff hΦmeas.aemeasurable (measurableSet_Icc.preimage measurable_snd)]
    exact hPy.mono fun p hp ↦
      ⟨div_nonneg (by linarith [hp.left]) hW.le, (div_le_one hW).mpr (by linarith [hp.right])⟩
  have hIntU := (integral_clippedSqLoss_eq_sqRisk hPmapY hhUmeas hhUbdd).right.left
  have hScale : ∀ p : α × ℝ, (h p.fst - p.snd) ^ 2 = W ^ 2 * (hU (Φ p).fst - (Φ p).snd) ^ 2 :=
    fun p ↦ by dsimp [hU, Φ]; field_simp [hW.ne']; ring
  refine ⟨?_, ?_⟩
  · rw [show (fun p : α × ℝ ↦ (h p.fst - p.snd) ^ 2) =
      fun p ↦ W ^ 2 * (hU (Φ p).fst - (Φ p).snd) ^ 2 from funext hScale]
    exact (hIntU.comp_measurable hΦmeas).const_mul (W ^ 2)
  · rw [sqRisk_def, sqRisk_def, integral_map (f := fun p : α × ℝ ↦ (hU p.fst - p.snd) ^ 2)
        hΦmeas.aemeasurable
        (((hhUmeas.comp measurable_fst).sub measurable_snd).pow_const 2).aestronglyMeasurable,
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ hScale)

private lemma sInf_sqRisk_mul_eq {α : Type*} [MeasurableSpace α] {W : ℝ} (hW2 : 0 < W ^ 2)
    (P PU : Measure (α × ℝ)) {ℋ ℋU : Set (α → ℝ)} (hℋUne : ℋU.Nonempty)
    (hIm : sqRisk P '' ℋ = (W ^ 2 * ·) '' (sqRisk PU '' ℋU)) :
    sInf (sqRisk P '' ℋ) = W ^ 2 * sInf (sqRisk PU '' ℋU) := by
  rw [hIm]; refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' hW2]
    refine le_csInf (hℋUne.image (sqRisk PU)) fun r hr ↦ ?_; rw [div_le_iff₀' hW2]
    exact csInf_le ⟨0, fun _ ⟨_, ⟨s, _, rfl⟩, h⟩ ↦ h ▸ mul_nonneg hW2.le (sqRisk_nonneg _ _)⟩
      ⟨r, hr, rfl⟩
  · refine le_csInf ((hℋUne.image (sqRisk PU)).image (W ^ 2 * ·)) fun _ h ↦ ?_
    rcases h with ⟨r, hr, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ sqRisk_nonneg _ _⟩ hr)
      hW2.le

/-- **Sample complexity upper bound on $[a, b]$**: if $\mathcal{H} \subseteq [a, b]^\alpha$
($a < b$, $W = b - a$) is nonempty, measurable, admits a countable pointwise-dense subclass,
and $\mathrm{fat}_{\varepsilon / (9 W)}(\mathcal{H}) \le d$ for $\varepsilon \in (0, W^2)$, then
$m \ge \frac{180^2 W^4}{\varepsilon^2}(48 d \ln^2(720 W^2 / \varepsilon) + 2\ln(2/\delta) + 1)$
admits a proper $(\varepsilon, \delta)$-agnostic PAC learner on $[a, b]$. -/
theorem exists_proper_agnosticPACLearner_Icc_of_fatShatteringDim_le {α : Type*} [MeasurableSpace α]
    {a b : ℝ} (hab : a < b) {ℋ : Set (α → ℝ)} (hℋne : ℋ.Nonempty)
    (hℋmeas : ∀ h ∈ ℋ, Measurable h) (hℋbdd : ∀ h ∈ ℋ, ∀ x, h x ∈ Set.Icc a b)
    (hℋsep : HasCountablePointwiseDense ℋ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hεW : ε < (b - a) ^ 2) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {d m : ℕ} (hdim : fatShatteringDim (ε / (9 * (b - a))) ℋ ≤ (d : ℕ∞))
    (hm : 180 ^ 2 * (b - a) ^ 4 / ε ^ 2 *
      (48 * (d : ℝ) * (Real.log (720 * (b - a) ^ 2 / ε)) ^ 2 +
        2 * Real.log (2 / δ) + 1) ≤ (m : ℝ)) :
    ∃ A : (Fin m → α × ℝ) → α → ℝ, IsProperAgnosticPACLearner a b ℋ ε δ A := by
  let W : ℝ := b - a; have hW : 0 < W := sub_pos.mpr hab; have hW2 : 0 < W ^ 2 := sq_pos_of_pos hW
  let toUnit : (α → ℝ) → (α → ℝ) := fun h x ↦ (h x - a) / W
  let ℋU : Set (α → ℝ) := toUnit '' ℋ; have hℋUne : ℋU.Nonempty := hℋne.image toUnit
  have hℋUmeas : ∀ h ∈ ℋU, Measurable h := by
    rintro _ ⟨h, hh, rfl⟩; exact ((hℋmeas h hh).sub measurable_const).div_const W
  have hℋUbdd : ∀ h ∈ ℋU, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨h, hh, rfl⟩ x; exact ⟨div_nonneg (by linarith [(hℋbdd h hh x).left]) hW.le,
      (div_le_one hW).mpr (by linarith [(hℋbdd h hh x).right])⟩
  have hℋUsep : HasCountablePointwiseDense ℋU := by
    rcases hℋsep with ⟨ℋ₀, hsub, hcnt, happrox⟩
    refine ⟨toUnit '' ℋ₀, Set.image_mono hsub, hcnt.image toUnit, ?_⟩
    rintro _ ⟨h, hh, rfl⟩; rcases happrox h hh with ⟨u, hu, hlim⟩
    exact ⟨fun k ↦ toUnit (u k), fun k ↦ ⟨u k, hu k, rfl⟩,
      fun x ↦ ((hlim x).sub tendsto_const_nhds).div_const W⟩
  let εU : ℝ := ε / W ^ 2
  have hdimU : fatShatteringDim (εU / 9) ℋU ≤ (d : ℕ∞) := by
    rw [show εU / 9 = (ε / (9 * W)) / W by dsimp [εU]; field_simp [hW.ne']]
    exact (fatShatteringDim_toUnit_le hW ℋ).trans hdim
  have hmU : 180 ^ 2 / εU ^ 2 *
      (48 * (d : ℝ) * (Real.log (720 / εU)) ^ 2 + 2 * Real.log (2 / δ) + 1) ≤ (m : ℝ) := by
    rw [show 180 ^ 2 / εU ^ 2 = 180 ^ 2 * W ^ 4 / ε ^ 2 by dsimp [εU]; field_simp [hW.ne', hε0.ne'],
      show 720 / εU = 720 * W ^ 2 / ε by dsimp [εU]; field_simp [hW.ne', hε0.ne']]; exact hm
  rcases exists_proper_agnosticPACLearner_of_fatShatteringDim_le hℋUne hℋUmeas hℋUbdd hℋUsep
    (div_pos hε0 hW2) ((div_lt_one hW2).mpr hεW) hδ0 hδ1 hdimU hmU with ⟨AU, hAUprop, hAU⟩
  let Φ : α × ℝ → α × ℝ := fun p ↦ (p.fst, (p.snd - a) / W)
  have hΦmeas : Measurable Φ :=
    measurable_fst.prodMk ((measurable_snd.sub measurable_const).div_const W)
  let A : (Fin m → α × ℝ) → α → ℝ := fun z x ↦ a + W * AU (fun i ↦ Φ (z i)) x
  have hAmem : ∀ z, A z ∈ ℋ := fun z ↦ by
    rcases hAUprop (fun i ↦ Φ (z i)) with ⟨h, hh, hhEq⟩; convert hh using 1; ext x
    have hcon := congrFun hhEq x; dsimp [A, toUnit] at hcon ⊢
    rw [← hcon]; field_simp [hW.ne']; ring
  refine ⟨A, hAmem, fun z ↦ hℋmeas (A z) (hAmem z), fun P hP hPy ↦ ?_⟩
  let PU : Measure (α × ℝ) := P.map Φ
  have hPUy : ∀ᵐ p ∂PU, p.snd ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_map_iff hΦmeas.aemeasurable (measurableSet_Icc.preimage measurable_snd)]
    exact hPy.mono fun p hp ↦
      ⟨div_nonneg (by linarith [hp.left]) hW.le, (div_le_one hW).mpr (by linarith [hp.right])⟩
  have hAU_spec := hAU.right PU hPUy
  let T : (Fin m → α × ℝ) → (Fin m → α × ℝ) := fun z i ↦ Φ (z i)
  have hTmeas : Measurable T := measurable_pi_iff.mpr fun i ↦ hΦmeas.comp (measurable_pi_apply i)
  have hPiMap := pi_map_comp_eq (m := m) P hΦmeas
  have hbw : a + W = b := by dsimp [W]; ring
  have hPyW : ∀ᵐ p ∂P, p.snd ∈ Set.Icc a (a + W) := by simpa only [hbw] using hPy
  have hRiskEq : ∀ z, sqRisk P (A z) = W ^ 2 * sqRisk PU (AU (T z)) := fun z ↦ by
    have hAff := sqRisk_affine_unit hW P (hℋmeas (A z) (hAmem z))
      (fun x ↦ by simpa only [hbw] using hℋbdd (A z) (hAmem z) x) hPyW
    rw [show (fun x ↦ (A z x - a) / W) = AU (T z) from funext fun x ↦ by
      dsimp [A, T]; field_simp [hW.ne']; ring] at hAff
    exact hAff.right
  have hInfEq : sInf (sqRisk P '' ℋ) = W ^ 2 * sInf (sqRisk PU '' ℋU) := by
    refine sInf_sqRisk_mul_eq hW2 P PU hℋUne ?_; ext y; constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨sqRisk PU (toUnit h), ⟨toUnit h, ⟨h, hh, rfl⟩, rfl⟩, (sqRisk_affine_unit hW P
        (hℋmeas h hh) (fun x ↦ by simpa only [hbw] using hℋbdd h hh x) hPyW).right.symm⟩
    · rintro ⟨_, ⟨_, ⟨h, hh, rfl⟩, rfl⟩, rfl⟩
      exact ⟨h, hh, (sqRisk_affine_unit hW P (hℋmeas h hh)
        (fun x ↦ by simpa only [hbw] using hℋbdd h hh x) hPyW).right⟩
  refine ⟨?_, ?_⟩
  · rw [show (fun z : Fin m → α × ℝ ↦ sqRisk P (A z)) =
        fun z ↦ W ^ 2 * sqRisk PU (AU (T z)) from funext hRiskEq]
    exact ((hPiMap ▸ hAU_spec.left).comp_measurable hTmeas).const_mul (W ^ 2)
  let G : Set (Fin m → α × ℝ) := {z | Integrable (fun p : α × ℝ ↦ (A z p.fst - p.snd) ^ 2) P ∧
    sqRisk P (A z) ≤ sInf (sqRisk P '' ℋ) + ε}
  let GU : Set (Fin m → α × ℝ) := {z' | Integrable (fun p : α × ℝ ↦ (AU z' p.fst - p.snd) ^ 2) PU ∧
    sqRisk PU (AU z') ≤ sInf (sqRisk PU '' ℋU) + εU}
  have hPreSub : T ⁻¹' GU ⊆ G := fun z hz ↦ by
    refine ⟨(sqRisk_affine_unit hW P (hℋmeas (A z) (hAmem z))
      (fun x ↦ by simpa only [hbw] using hℋbdd (A z) (hAmem z) x) hPyW).left, ?_⟩
    rw [hRiskEq z, hInfEq]
    have hmul := mul_le_mul_of_nonneg_left hz.right hW2.le
    rw [mul_add, show W ^ 2 * εU = ε by dsimp [εU]; field_simp [hW.ne']] at hmul; exact hmul
  have hGU_null : NullMeasurableSet GU (Measure.pi fun _ : Fin m ↦ PU) := by
    rw [show GU = {z' | sqRisk PU (AU z') ≤ sInf (sqRisk PU '' ℋU) + εU} by
      ext z'; change (_ ∧ _) ↔ _; exact ⟨fun h ↦ h.right, fun h ↦
        ⟨(integral_clippedSqLoss_eq_sqRisk hPUy (hℋUmeas _ (hAUprop z'))
          (hℋUbdd _ (hAUprop z'))).right.left, h⟩⟩]
    exact hAU_spec.left.nullMeasurableSet_preimage measurableSet_Iic
  rw [hPiMap] at hGU_null; refine hAU_spec.right.trans ?_
  rw [hPiMap, Measure.real_def, Measure.map_apply₀ hTmeas.aemeasurable hGU_null]
  exact measureReal_mono hPreSub (measure_ne_top (Measure.pi fun _ : Fin m ↦ P) _)

/-- **Upper bound on arbitrary $[a, b]$**: if $\mathcal{H} \subseteq [a, b]^\alpha$ ($a < b$) is
nonempty, measurable, admits a countable pointwise-dense subclass, and
$\mathrm{fat}_\gamma(\mathcal{H}) < \infty$ for all $\gamma > 0$, then $\mathcal{H}$ is properly
agnostic PAC learnable with squared loss on $[a, b]$. -/
theorem isProperlyAgnosticPACLearnableOn_of_forall_fatShatteringDim_lt_top {α : Type*}
    [MeasurableSpace α] {a b : ℝ} (hab : a < b) {ℋ : Set (α → ℝ)} (hℋne : ℋ.Nonempty)
    (hℋmeas : ∀ h ∈ ℋ, Measurable h) (hℋbdd : ∀ h ∈ ℋ, ∀ x, h x ∈ Set.Icc a b)
    (hℋsep : HasCountablePointwiseDense ℋ) (hdim : ∀ γ > 0, fatShatteringDim γ ℋ < ⊤) :
    IsProperlyAgnosticPACLearnableOn a b ℋ := by
  intro ε hε δ hδ; let W : ℝ := b - a; have hW : 0 < W := sub_pos.mpr hab
  by_cases hεW : ε < W ^ 2
  · have hfin : fatShatteringDim (ε / (9 * W)) ℋ ≠ ⊤ :=
      (hdim (ε / (9 * W)) (div_pos hε (by positivity))).ne
    lift fatShatteringDim (ε / (9 * W)) ℋ to ℕ using hfin with d hd
    let B : ℝ := 180 ^ 2 * W ^ 4 / ε ^ 2 *
      (48 * (d : ℝ) * (Real.log (720 * W ^ 2 / ε)) ^ 2 + 2 * Real.log (2 / δ) + 1)
    rcases exists_proper_agnosticPACLearner_Icc_of_fatShatteringDim_le hab hℋne hℋmeas hℋbdd hℋsep
      hε hεW hδ.left hδ.right (d := d) (m := Nat.ceil B) hd.symm.le (Nat.le_ceil B) with ⟨A, hA⟩
    exact ⟨Nat.ceil B, A, hA⟩
  · push Not at hεW; rcases hℋne with ⟨h₀, hh₀⟩
    refine ⟨0, fun _ ↦ h₀, fun _ ↦ hh₀, fun _ ↦ hℋmeas h₀ hh₀, fun P hP hPy ↦ ?_⟩
    have hbw : a + W = b := by dsimp [W]; ring
    have hPyW : ∀ᵐ p ∂P, p.snd ∈ Set.Icc a (a + W) := by simpa only [hbw] using hPy
    have hAff := sqRisk_affine_unit hW P (hℋmeas h₀ hh₀)
      (fun x ↦ by simpa only [hbw] using hℋbdd h₀ hh₀ x) hPyW
    have hleW2 : sqRisk P h₀ ≤ W ^ 2 := by
      rw [sqRisk_def]; refine (integral_mono_ae hAff.left (integrable_const (W ^ 2)) (hPy.mono
        fun p hp ↦ ?_)).trans_eq (by simp)
      have hb₀ := hℋbdd h₀ hh₀ p.fst
      have habs : |h₀ p.fst - p.snd| ≤ W := by
        dsimp only [W]
        exact abs_le.mpr ⟨by linarith [hp.right, hb₀.left], by linarith [hp.left, hb₀.right]⟩
      nlinarith [sq_abs (h₀ p.fst - p.snd), abs_nonneg (h₀ p.fst - p.snd)]
    have hnonneg : 0 ≤ sInf (sqRisk P '' ℋ) :=
      le_csInf ⟨sqRisk P h₀, h₀, hh₀, rfl⟩ fun _ ⟨_, _, h⟩ ↦ h ▸ sqRisk_nonneg P _
    have hGood : {z : Fin 0 → α × ℝ | Integrable (fun p : α × ℝ ↦ (h₀ p.fst - p.snd) ^ 2) P ∧
        sqRisk P h₀ ≤ sInf (sqRisk P '' ℋ) + ε} = Set.univ := by
      ext _; simp only [Set.mem_univ, iff_true]; exact ⟨hAff.left, by linarith⟩
    refine ⟨aemeasurable_const, ?_⟩; rw [hGood, probReal_univ]; linarith [hδ.left]

end UpperBound

/-! ### 3. No-Free-Lunch Lower Bound and Full Characterization -/

section LowerBoundAndCharacterization

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  induction s using Finset.cons_induction <;> simp [add_apply, *]

private lemma integrable_dirac_of_measurable {α : Type*} [MeasurableSpace α] (a : α) {f : α → ℝ}
    (hf : Measurable f) : Integrable f (Measure.dirac a) :=
  ⟨hf.aestronglyMeasurable,
    by rw [HasFiniteIntegral, lintegral_dirac' _ hf.eNorm]; exact eNorm_lt_top⟩

private lemma integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) ∧ ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  induction s using Finset.cons_induction with
  | empty => simp [integrable_zero_measure]
  | cons a s _ ih =>
    have haI := hf a (Finset.mem_cons_self a s)
    have hsI := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    exact ⟨by rw [Finset.sum_cons]; exact haI.add_measure hsI.left,
      by rw [Finset.sum_cons, Finset.sum_cons, integral_add_measure haI hsI.left, hsI.right]⟩

private def unitPointWt {α : Type*} {N : ℕ} (x : Fin N → α) (h : α → ℝ)
    (ib : Fin N × Bool) : ℝ := if ib.snd then h (x ib.fst) else 1 - h (x ib.fst)

private def unitPointAtom {α : Type*} {N : ℕ} (x : Fin N → α) (ib : Fin N × Bool) : α × ℝ :=
  (x ib.fst, if ib.snd then (1 : ℝ) else 0)

private def unitPointProb {α : Type*} [MeasurableSpace α] {N : ℕ} (x : Fin N → α) (h : α → ℝ) :
    Measure (α × ℝ) := ((N : ℝ≥0∞)⁻¹) • ∑ ib : Fin N × Bool,
  ENNReal.ofReal (unitPointWt x h ib) • Measure.dirac (unitPointAtom x ib)

private lemma isProbabilityMeasure_unitPointProb {α : Type*} [MeasurableSpace α] {N : ℕ}
    (hNpos : 0 < N) (x : Fin N → α) {h : α → ℝ} (hbdd : ∀ i, h (x i) ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (unitPointProb x h) := ⟨by
  simp only [unitPointProb, smul_apply, finset_sum_measure_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, Fintype.sum_prod_type]
  have hsum1 : ∀ i : Fin N, ∑ b : Bool, ENNReal.ofReal (unitPointWt x h (i, b)) = 1 := fun i ↦ by
    rw [Fintype.sum_bool, unitPointWt, unitPointWt]; simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (hbdd i).left (sub_nonneg.mpr (hbdd i).right), add_sub_cancel,
      ENNReal.ofReal_one]
  simp only [hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hNpos.ne') (ENNReal.natCast_ne_top N)⟩

private lemma unitPointProb_ae_snd {α : Type*} [MeasurableSpace α] {N : ℕ} (x : Fin N → α)
    (h : α → ℝ) : ∀ᵐ p ∂(unitPointProb x h), p.snd = 0 ∨ p.snd = 1 := by
  have hMeas : MeasurableSet {p : α × ℝ | p.snd = 0 ∨ p.snd = 1}ᶜ :=
    (((measurableSet_singleton 0).union (measurableSet_singleton 1)).preimage measurable_snd).compl
  refine ae_iff.mpr ?_; change (unitPointProb x h) {p : α × ℝ | p.snd = 0 ∨ p.snd = 1}ᶜ = 0
  simp only [unitPointProb, smul_apply, finset_sum_measure_apply, smul_eq_mul,
    Measure.dirac_apply' _ hMeas]
  have hzero : ∀ ib : Fin N × Bool, Set.indicator {p : α × ℝ | p.snd = 0 ∨ p.snd = 1}ᶜ
      (1 : α × ℝ → ℝ≥0∞) (unitPointAtom x ib) = 0 := fun ib ↦ by
    rw [Set.indicator_of_notMem]; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
    rcases ib.snd <;> simp [unitPointAtom]
  simp [hzero]

private lemma unitPointProb_integrable {α : Type*} [MeasurableSpace α] {N : ℕ} (hNpos : 0 < N)
    (x : Fin N → α) (h : α → ℝ) {f : α → ℝ} (hf : Measurable f) :
    Integrable (fun p : α × ℝ ↦ (f p.fst - p.snd) ^ 2) (unitPointProb x h) :=
  ((integral_finset_sum_measure Finset.univ _ fun _ _ ↦ (integrable_dirac_of_measurable _
      (((hf.comp measurable_fst).sub measurable_snd).pow_const 2)).smul_measure
    ENNReal.ofReal_lt_top.ne).left).smul_measure
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hNpos.ne'))

private lemma unitPointProb_sqRisk_excess {α : Type*} [MeasurableSpace α] {N : ℕ}
    (hNpos : 0 < N) (x : Fin N → α) {ℋ : Set (α → ℝ)} (hℋmeas : ∀ g ∈ ℋ, Measurable g)
    {h : α → ℝ} (hh : h ∈ ℋ) (hbdd : ∀ i, h (x i) ∈ Set.Icc (0 : ℝ) 1)
    {f : α → ℝ} (hf : Measurable f) :
    sqRisk (unitPointProb x h) f - sInf (sqRisk (unitPointProb x h) '' ℋ) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (f (x i) - h (x i)) ^ 2 := by
  have hNRealPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hFormula : ∀ g : α → ℝ, Measurable g → sqRisk (unitPointProb x h) g =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ((g (x i) - h (x i)) ^ 2 + h (x i) * (1 - h (x i))) :=
    fun g hg ↦ by
      let φ : α × ℝ → ℝ := fun p ↦ (g p.fst - p.snd) ^ 2
      have hφMeas : Measurable φ := ((hg.comp measurable_fst).sub measurable_snd).pow_const 2
      have hTerm : ∀ ib ∈ (Finset.univ : Finset (Fin N × Bool)), Integrable φ
          (ENNReal.ofReal (unitPointWt x h ib) • Measure.dirac (unitPointAtom x ib)) := fun ib _ ↦
        (integrable_dirac_of_measurable _ hφMeas).smul_measure ENNReal.ofReal_lt_top.ne
      rw [sqRisk_def, unitPointProb, integral_smul_measure, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, (integral_finset_sum_measure Finset.univ _ hTerm).right,
        Fintype.sum_prod_type]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_bool, integral_smul_measure, integral_smul_measure,
        integral_dirac' _ _ hφMeas.stronglyMeasurable,
        integral_dirac' _ _ hφMeas.stronglyMeasurable]
      simp only [unitPointWt, unitPointAtom, ↓reduceIte, Bool.false_eq_true, smul_eq_mul,
        ENNReal.toReal_ofReal (hbdd i).left, ENNReal.toReal_ofReal (sub_nonneg.mpr (hbdd i).right)]
      dsimp [φ]; ring
  have hInf : sInf (sqRisk (unitPointProb x h) '' ℋ) = sqRisk (unitPointProb x h) h := by
    refine le_antisymm (csInf_le ⟨0, fun _ ⟨_, _, hq⟩ ↦ hq ▸ sqRisk_nonneg _ _⟩ ⟨h, hh, rfl⟩)
      (le_csInf ⟨sqRisk (unitPointProb x h) h, h, hh, rfl⟩ ?_); rintro _ ⟨g, hg, rfl⟩
    rw [hFormula g (hℋmeas g hg), hFormula h (hℋmeas h hh)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hNRealPos.le)
    rw [sub_self, zero_pow (by norm_num)]; linarith [sq_nonneg (g (x i) - h (x i))]
  rw [hInf, hFormula f hf, hFormula h (hℋmeas h hh), ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma pi_unitPointProb_eq {α : Type*} [MeasurableSpace α] {N : ℕ} (hNpos : 0 < N)
    (m : ℕ) (x : Fin N → α) {h : α → ℝ} (hbdd : ∀ i, h (x i) ∈ Set.Icc (0 : ℝ) 1) :
    let P := unitPointProb x h
    let s : (Fin m → Fin N × Bool) → Fin m → α × ℝ := fun jb t ↦ unitPointAtom x (jb t)
    let w : (Fin m → Fin N × Bool) → ℝ≥0∞ := fun jb ↦
      ((N : ℝ≥0∞)⁻¹) ^ m * ∏ t : Fin m, ENNReal.ofReal (unitPointWt x h (jb t))
    Measure.pi (fun _ : Fin m ↦ P) = ∑ jb : Fin m → Fin N × Bool, w jb • Measure.dirac (s jb) := by
  intro P s w; have := isProbabilityMeasure_unitPointProb hNpos x hbdd
  refine Measure.pi_eq fun S hS ↦ ?_
  have hLHS : ∏ t : Fin m, P (S t) = ((N : ℝ≥0∞)⁻¹) ^ m * ∑ jb : Fin m → Fin N × Bool,
      (∏ t : Fin m, ENNReal.ofReal (unitPointWt x h (jb t))) *
        ∏ t : Fin m, (S t).indicator (1 : α × ℝ → ℝ≥0∞) (unitPointAtom x (jb t)) := by
    have hP : ∀ t : Fin m, P (S t) = (N : ℝ≥0∞)⁻¹ * ∑ ib : Fin N × Bool,
        ENNReal.ofReal (unitPointWt x h ib) * (S t).indicator 1 (unitPointAtom x ib) := fun t ↦ by
      simp [P, unitPointProb, smul_apply, Measure.dirac_apply' _ (hS t), smul_eq_mul]
    simp_rw [hP, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Fintype.prod_sum]; simp only [Finset.prod_mul_distrib]
  have hInd : ∀ jb : Fin m → Fin N × Bool,
      (Set.univ.pi S).indicator (1 : (Fin m → α × ℝ) → ℝ≥0∞) (s jb) =
        ∏ t : Fin m, (S t).indicator (1 : α × ℝ → ℝ≥0∞) (unitPointAtom x (jb t)) := fun jb ↦ by
    by_cases hAll : ∀ t : Fin m, unitPointAtom x (jb t) ∈ S t
    · rw [Set.indicator_of_mem (fun t _ ↦ hAll t), Pi.one_apply,
        Finset.prod_eq_one fun t _ ↦ by rw [Set.indicator_of_mem (hAll t), Pi.one_apply]]
    · push Not at hAll; rcases hAll with ⟨t₀, ht₀⟩
      rw [Set.indicator_of_notMem fun hmem ↦ ht₀ (Set.mem_pi.mp hmem t₀ (Set.mem_univ t₀)),
        Finset.prod_eq_zero (Finset.mem_univ t₀) (Set.indicator_of_notMem ht₀ _)]
  rw [hLHS, finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.univ_pi hS), hInd]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun jb _ ↦ by dsimp [w]; rw [mul_assoc]

private lemma pi_unitPointProb_bad_le_of_aemeasurable {α : Type*} [MeasurableSpace α]
    {N m : ℕ} (hNpos : 0 < N) (x : Fin N → α) {h : α → ℝ}
    (hbdd : ∀ i, h (x i) ∈ Set.Icc (0 : ℝ) 1) (f : (Fin m → α × ℝ) → ℝ) (c₀ : ℝ)
    (hAEM : AEMeasurable f (Measure.pi fun _ : Fin m ↦ unitPointProb x h)) :
    (Measure.pi fun _ : Fin m ↦ unitPointProb x h).real {z | f z < c₀} ≤
      (N : ℝ)⁻¹ ^ m * ∑ jb : Fin m → Fin N × Bool,
        if f (fun t ↦ unitPointAtom x (jb t)) < c₀ then 1 else 0 := by
  let P := unitPointProb x h; let μ := Measure.pi fun _ : Fin m ↦ P
  let s : (Fin m → Fin N × Bool) → Fin m → α × ℝ := fun jb t ↦ unitPointAtom x (jb t)
  let w : (Fin m → Fin N × Bool) → ℝ≥0∞ := fun jb ↦
    ((N : ℝ≥0∞)⁻¹) ^ m * ∏ t : Fin m, ENNReal.ofReal (unitPointWt x h (jb t))
  rcases hAEM with ⟨g, hgMeas, hae⟩
  have hBgMeas : MeasurableSet {z | g z < c₀} := measurableSet_lt hgMeas measurable_const
  have hCon : μ.real {z | f z < c₀} = μ.real {z | g z < c₀} :=
    measureReal_congr (hae.mono fun z hz ↦ by simp [hz])
  let N₀ : Set (Fin m → α × ℝ) := toMeasurable μ {z | f z ≠ g z}
  have hN₀meas : MeasurableSet N₀ := measurableSet_toMeasurable μ _
  have hN₀null : μ N₀ = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hae
  have hPiEq : μ = ∑ jb : Fin m → Fin N × Bool, w jb • Measure.dirac (s jb) :=
    pi_unitPointProb_eq hNpos m x hbdd
  have hPowNeTop : ((N : ℝ≥0∞)⁻¹) ^ m ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hNpos.ne'))
  have hWLeEnn : ∀ jb, w jb ≤ ((N : ℝ≥0∞)⁻¹) ^ m := fun jb ↦
    mul_le_of_le_one_right zero_le <| Finset.prod_le_one fun t _ ↦ ENNReal.ofReal_le_one.mpr <| by
      have hm := hbdd (jb t).fst
      cases hjb : (jb t).snd <;> simp [unitPointWt, hjb] <;> linarith [hm.left, hm.right]
  have hWle : ∀ jb, (w jb).toReal ≤ (N : ℝ)⁻¹ ^ m := fun jb ↦
    (ENNReal.toReal_mono hPowNeTop (hWLeEnn jb)).trans_eq
      (by simp [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast])
  rw [hCon, Measure.real_def, hPiEq, finset_sum_measure_apply]
  have hNeTop : ∀ jb ∈ (Finset.univ : Finset (Fin m → Fin N × Bool)),
      (w jb • Measure.dirac (s jb)) {z | g z < c₀} ≠ ⊤ := fun jb _ ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hBgMeas]
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top hPowNeTop (hWLeEnn jb))
      (by by_cases h : s jb ∈ {z | g z < c₀} <;> simp [h])
  rw [ENNReal.toReal_sum hNeTop, Finset.mul_sum]; refine Finset.sum_le_sum fun jb _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hBgMeas, ENNReal.toReal_mul]
  by_cases hw0 : w jb = 0
  · simp only [hw0, ENNReal.toReal_zero, zero_mul]; split_ifs <;> positivity
  · have hsNotN₀ : s jb ∉ N₀ := fun hsIn ↦ by
      have hTermLe : w jb * (Measure.dirac (s jb)) N₀ ≤ μ N₀ := by
        rw [hPiEq, finset_sum_measure_apply]; exact Finset.single_le_sum
          (f := fun j ↦ (w j • Measure.dirac (s j)) N₀) (fun _ _ ↦ zero_le) (Finset.mem_univ jb)
      rw [Measure.dirac_apply' _ hN₀meas, Set.indicator_of_mem hsIn, Pi.one_apply, mul_one,
        hN₀null, nonpos_iff_eq_zero] at hTermLe; exact hw0 hTermLe
    have hfg : f (s jb) = g (s jb) := by
      by_contra hne; exact hsNotN₀ (subset_toMeasurable μ {z | f z ≠ g z} hne)
    by_cases hmem : g (s jb) < c₀
    · rw [Set.indicator_of_mem hmem, Pi.one_apply, ENNReal.toReal_one, mul_one,
        ite_eq_left (hfg ▸ hmem), mul_one]; exact hWle jb
    · have hnot : ¬f (s jb) < c₀ := fun hlt ↦ hmem (hfg ▸ hlt)
      rw [Set.indicator_of_notMem hmem, ENNReal.toReal_zero, mul_zero,
        ite_eq_right hnot, mul_zero]

private lemma aemeasurable_pi_unitPointProb {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {N m : ℕ} (hNpos : 0 < N) (x : Fin N → α) {h : α → ℝ}
    (hbdd : ∀ i, h (x i) ∈ Set.Icc (0 : ℝ) 1) (f : (Fin m → α × ℝ) → ℝ) :
    AEMeasurable f (Measure.pi fun _ : Fin m ↦ unitPointProb x h) := by
  classical
  let μ := Measure.pi fun _ : Fin m ↦ unitPointProb x h
  let s : (Fin m → Fin N × Bool) → Fin m → α × ℝ := fun jb t ↦ unitPointAtom x (jb t)
  let S : Finset (Fin m → α × ℝ) := Finset.univ.image s
  have hNull : μ (S : Set (Fin m → α × ℝ))ᶜ = 0 := by
    dsimp [μ]; rw [pi_unitPointProb_eq hNpos m x hbdd, finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun jb _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ S.finite_toSet.measurableSet.compl,
      Set.indicator_of_notMem (by simp [S, s]), mul_zero]
  let g : (Fin m → α × ℝ) → ℝ := fun z ↦ ∑ z₀ ∈ S, Set.indicator ({z₀} : Set _) (fun _ ↦ f z₀) z
  have hgMeas : Measurable g :=
    Finset.measurable_sum S fun z₀ _ ↦ measurable_const.indicator (measurableSet_singleton z₀)
  have hae : f =ᵐ[μ] g := (ae_iff.mpr hNull).mono fun z hz ↦ by
    dsimp [g]; rw [Finset.sum_eq_single z (fun z₀ _ hne ↦ Set.indicator_of_notMem
      (by simp [hne.symm]) _) (fun hzS ↦ False.elim (hzS (Finset.mem_coe.mp hz)))]
    simp [Set.indicator_of_mem]
  exact hgMeas.aemeasurable.congr hae.symm

private lemma coinMeasure_prob :
    IsProbabilityMeasure (((2 : ℝ≥0∞)⁻¹) • Measure.count : Measure Bool) := ⟨by
  simp only [smul_apply, Measure.count_univ, smul_eq_mul, ENat.card_eq_coe_natCard,
    Nat.card_eq_fintype_card, Fintype.card_bool]; norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private lemma exists_good_coin_unitPointProb {α : Type*} [MeasurableSpace α]
    {ℋ : Set (α → ℝ)} (hℋmeas : ∀ h ∈ ℋ, Measurable h)
    {γ : ℝ} (hγ : 0 < γ) {m N : ℕ} (hN : N = 8 * (m + 2))
    (A : (Fin m → α × ℝ) → α → ℝ) (hAmeas : ∀ z, Measurable (A z))
    (x : Fin N → α) (r : Fin N → ℝ) (hb : (Fin N → Bool) → α → ℝ) (hb_mem : ∀ b, hb b ∈ ℋ)
    (hb_spec : ∀ b i, γ ≤ (if b i then (1 : ℝ) else -1) * (hb b (x i) - r i))
    (hb_bdd : ∀ b i, hb b (x i) ∈ Set.Icc (0 : ℝ) 1)
    (hAem : ∀ b, AEMeasurable (fun z ↦ sqRisk (unitPointProb x (hb b)) (A z))
      (Measure.pi fun _ : Fin m ↦ unitPointProb x (hb b))) :
    ∃ bStar : Fin N → Bool, (Measure.pi fun _ : Fin m ↦ unitPointProb x (hb bStar)).real
      {z | sqRisk (unitPointProb x (hb bStar)) (A z) -
        sInf (sqRisk (unitPointProb x (hb bStar)) '' ℋ) < γ ^ 2 / 4} < 1 / 4 := by
  classical
  have hNpos : 0 < N := by omega
  have hNRealPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  let s : (Fin m → Fin N × Bool) → Fin m → α × ℝ := fun jb t ↦ unitPointAtom x (jb t)
  let ν : Measure (Fin N → Bool) :=
    Measure.pi fun _ : Fin N ↦ (((2 : ℝ≥0∞)⁻¹) • Measure.count : Measure Bool)
  have hcoin := coinMeasure_prob
  let σ : (Fin m → Fin N × Bool) → Fin N → Bool := fun jb i ↦ decide (r i ≤ A (s jb) (x i))
  have hHoeffAvg : ∀ jb : Fin m → Fin N × Bool,
      ν.real {b | sqRisk (unitPointProb x (hb b)) (A (s jb)) -
        sInf (sqRisk (unitPointProb x (hb b)) '' ℋ) < γ ^ 2 / 4} ≤ Real.exp (-((N : ℝ) / 8)) :=
    fun jb ↦ by
      let gZ : Fin N → Bool → ℝ := fun i u ↦ if u = σ jb i then 1 else 0
      let Z : Fin N → (Fin N → Bool) → ℝ := fun i b ↦ gZ i (b i)
      have hZindep : iIndepFun Z ν :=
        iIndepFun_pi fun _ ↦ (Measurable.of_discrete (α := Bool)).aemeasurable
      have hZmeas : ∀ i : Fin N, AEMeasurable (Z i) ν :=
        fun i ↦ ((Measurable.of_discrete (f := gZ i)).comp (measurable_pi_apply i)).aemeasurable
      have hZmem : ∀ i : Fin N, ∀ᵐ b ∂ν, Z i b ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
        ae_of_all _ fun b ↦ by by_cases h : b i = σ jb i <;> simp [Z, gZ, h]
      have hZexp : ∀ i : Fin N, ∫ b, Z i b ∂ν = 1 / 2 := fun i ↦ by
        have hMap := (measurePreserving_eval
          (fun _ : Fin N ↦ (((2 : ℝ≥0∞)⁻¹) • Measure.count : Measure Bool)) i).map_eq
        have hint : ∫ b, Z i b ∂ν = ∫ u : Bool, gZ i u ∂(Measure.map (Function.eval i) ν) :=
          (integral_map (μ := ν) (measurable_pi_apply i).aemeasurable
            (Measurable.of_discrete (f := gZ i)).aestronglyMeasurable).symm
        rw [hint, hMap, integral_fintype Integrable.of_finite]
        have hwt : ∀ u : Bool, (((2 : ℝ≥0∞)⁻¹) • Measure.count : Measure Bool).real {u} = 1 / 2 :=
          fun u ↦ by rw [Measure.real_def, smul_apply, Measure.count_singleton u, smul_eq_mul,
            mul_one, ENNReal.toReal_inv]; norm_num
        simp_rw [hwt, gZ, smul_eq_mul, Fintype.sum_bool]; cases σ jb i <;> norm_num
      have hSub : {b | sqRisk (unitPointProb x (hb b)) (A (s jb)) -
            sInf (sqRisk (unitPointProb x (hb b)) '' ℋ) < γ ^ 2 / 4} ⊆
          {b | (1 / 4 : ℝ) ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, (Z i b - ∫ b', Z i b' ∂ν)} := fun b hlt ↦ by
        dsimp only [Set.mem_ofPred_eq] at hlt ⊢
        rw [unitPointProb_sqRisk_excess hNpos x hℋmeas (hb_mem b) (hb_bdd b) (hAmeas (s jb))] at hlt
        have hDiffGe : ∀ i : Fin N, b i ≠ σ jb i → γ ^ 2 ≤ (A (s jb) (x i) - hb b (x i)) ^ 2 := by
          intro i hne; have hbs := hb_spec b i
          rcases hbt : b i with _ | _ <;> simp only [hbt, Bool.false_eq_true, ↓reduceIte] at hbs
          · have hσ : σ jb i = true := by
              cases h : σ jb i <;> [exact absurd (hbt.trans h.symm) hne; rfl]
            have hrle : r i ≤ A (s jb) (x i) := of_decide_eq_true hσ; nlinarith
          · have hσ : σ jb i = false := by
              cases h : σ jb i <;> [rfl; exact absurd (hbt.trans h.symm) hne]
            have hrlt : A (s jb) (x i) < r i := not_le.mp (of_decide_eq_false hσ); nlinarith
        let mismatch : Finset (Fin N) := Finset.univ.filter (fun i ↦ b i ≠ σ jb i)
        have hsumGe : (mismatch.card : ℝ) * γ ^ 2 ≤
            ∑ i : Fin N, (A (s jb) (x i) - hb b (x i)) ^ 2 :=
          (by rw [Finset.sum_const, nsmul_eq_mul] :
              (mismatch.card : ℝ) * γ ^ 2 = ∑ _ ∈ mismatch, γ ^ 2).trans_le
            ((Finset.sum_le_sum fun i hi ↦ hDiffGe i (Finset.mem_filter.mp hi).right).trans
              (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _))
        have hlt2 := (inv_mul_lt_iff₀ hNRealPos).mp hlt
        have hCardLt : (mismatch.card : ℝ) < (N : ℝ) / 4 := by
          have : 0 < γ ^ 2 := sq_pos_of_pos hγ; nlinarith
        have hMatchPlus : ∑ i : Fin N, Z i b + (mismatch.card : ℝ) = (N : ℝ) := by
          rw [show ∑ i : Fin N, Z i b = ((Finset.univ.filter (fun i ↦ b i = σ jb i)).card : ℝ) by
            simp [Z, gZ, Finset.sum_boole],
            show Finset.univ.filter (fun i ↦ b i = σ jb i) = mismatchᶜ by ext i; simp [mismatch]]
          exact_mod_cast (Finset.card_compl_add_card mismatch).trans (Fintype.card_fin N)
        simp_rw [hZexp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        rw [show (1 / 4 : ℝ) = (N : ℝ)⁻¹ * ((N : ℝ) / 4) by field_simp [hNRealPos.ne']]
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hNRealPos.le)
      refine (measureReal_mono hSub (measure_ne_top ν _)).trans
        ((hoeffding_empiricalMean_ge_le hZindep hZmeas hZmem (by norm_num : (0 : ℝ) ≤ 1)
          (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans (Real.exp_le_exp.mpr ?_))
      rw [show -2 * (N : ℝ) * (1 / 4 : ℝ) ^ 2 / (1 - 0) ^ 2 = -((N : ℝ) / 8) by ring]
  let F : (Fin N → Bool) → ℝ := fun b ↦ (Measure.pi fun _ : Fin m ↦ unitPointProb x (hb b)).real
    {z | sqRisk (unitPointProb x (hb b)) (A z) -
      sInf (sqRisk (unitPointProb x (hb b)) '' ℋ) < γ ^ 2 / 4}
  let ind : (Fin m → Fin N × Bool) → (Fin N → Bool) → ℝ := fun jb b ↦
    if sqRisk (unitPointProb x (hb b)) (A (s jb)) -
      sInf (sqRisk (unitPointProb x (hb b)) '' ℋ) < γ ^ 2 / 4 then 1 else 0
  have hIndMeas : ∀ jb, MeasurableSet {b | sqRisk (unitPointProb x (hb b)) (A (s jb)) -
      sInf (sqRisk (unitPointProb x (hb b)) '' ℋ) < γ ^ 2 / 4} := fun _ ↦ .of_discrete
  have hPointF : ∀ b : Fin N → Bool, F b ≤ (N : ℝ)⁻¹ ^ m * ∑ jb : Fin m → Fin N × Bool, ind jb b :=
    fun b ↦ by
      have hbd := pi_unitPointProb_bad_le_of_aemeasurable hNpos x (hb_bdd b)
        (fun z ↦ sqRisk (unitPointProb x (hb b)) (A z))
        (sInf (sqRisk (unitPointProb x (hb b)) '' ℋ) + γ ^ 2 / 4) (hAem b)
      dsimp only [F, ind] at hbd ⊢; simp only [sub_lt_iff_lt_add'] at hbd ⊢; exact hbd
  have hExpAlg : (N : ℝ)⁻¹ ^ m * ∑ _jb : Fin m → Fin N × Bool, Real.exp (-((N : ℝ) / 8)) =
      (2 / Real.exp 1) ^ m * (Real.exp 1) ^ (-2 : ℤ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_bool, mul_pow, nsmul_eq_mul,
      show -((N : ℝ) / 8) = (m : ℝ) * (-1 : ℝ) + (-2 : ℝ) by subst hN; push_cast; ring,
      Real.exp_add, Real.exp_nat_mul, Real.exp_neg, Real.exp_neg]
    simp only [Fintype.card_fin]
    have hExp2 : (Real.exp 2)⁻¹ = (Real.exp 1) ^ (-2 : ℤ) := by
      rw [zpow_neg, show (Real.exp 1) ^ (2 : ℤ) = (Real.exp 1) ^ 2 by norm_cast,
        ← Real.exp_nat_mul, Nat.cast_ofNat, mul_one]
    have hCancel : (N : ℝ)⁻¹ ^ m * (N : ℝ) ^ m = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hNRealPos.ne', one_pow]
    push_cast
    rw [show (N : ℝ)⁻¹ ^ m * ((N : ℝ) ^ m * 2 ^ m * ((Real.exp 1)⁻¹ ^ m * (Real.exp 2)⁻¹)) =
      ((N : ℝ)⁻¹ ^ m * (N : ℝ) ^ m) * (2 / Real.exp 1) ^ m * (Real.exp 2)⁻¹ by
      rw [div_pow, div_eq_mul_inv, inv_pow]; ring, hCancel, one_mul, hExp2]
  have hExpLt : (2 / Real.exp 1) ^ m * (Real.exp 1) ^ (-2 : ℤ) < 1 / 4 := by
    have hpowLe : (2 / Real.exp 1) ^ m ≤ 1 := pow_le_one₀ (by positivity)
      ((div_le_one (Real.exp_pos 1)).mpr (by linarith [Real.exp_one_gt_d9]))
    have hzpowLt : (Real.exp 1) ^ (-2 : ℤ) < 1 / 4 := by
      rw [zpow_neg, show (Real.exp 1) ^ (2 : ℤ) = (Real.exp 1) ^ 2 by norm_cast, one_div]
      exact inv_strictAnti₀ (by norm_num) (by nlinarith [Real.exp_one_gt_d9] : 4 < (Real.exp 1) ^ 2)
    exact (mul_le_mul_of_nonneg_right hpowLe (zpow_nonneg (Real.exp_pos 1).le _)).trans_lt
      (by linarith)
  have hSumInt : ∀ s₀ : Finset (Fin m → Fin N × Bool),
      ∫ b, ∑ jb ∈ s₀, ind jb b ∂ν = ∑ jb ∈ s₀, ∫ b, ind jb b ∂ν := fun s₀ ↦ by
    induction s₀ using Finset.cons_induction with
    | empty => simp
    | cons a t _ ih =>
      simp_rw [Finset.sum_cons, integral_add Integrable.of_finite Integrable.of_finite, ih]
  have hIntLt : ∫ b, F b ∂ν < 1 / 4 := calc
    ∫ b, F b ∂ν ≤ ∫ b, (N : ℝ)⁻¹ ^ m * ∑ jb : Fin m → Fin N × Bool, ind jb b ∂ν :=
      integral_mono Integrable.of_finite Integrable.of_finite hPointF
    _ = (N : ℝ)⁻¹ ^ m * ∑ jb : Fin m → Fin N × Bool,
          ν.real {b | sqRisk (unitPointProb x (hb b)) (A (s jb)) -
            sInf (sqRisk (unitPointProb x (hb b)) '' ℋ) < γ ^ 2 / 4} := by
      rw [integral_const_mul, hSumInt]; congr 1; refine Finset.sum_congr rfl fun jb _ ↦ ?_
      rw [show ind jb = Set.indicator {b | sqRisk (unitPointProb x (hb b)) (A (s jb)) -
          sInf (sqRisk (unitPointProb x (hb b)) '' ℋ) < γ ^ 2 / 4} (fun _ ↦ (1 : ℝ)) from
        funext fun b ↦ by simp [ind, Set.indicator_apply], integral_indicator (hIndMeas jb),
        setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    _ ≤ (N : ℝ)⁻¹ ^ m * ∑ _jb : Fin m → Fin N × Bool, Real.exp (-((N : ℝ) / 8)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun jb _ ↦ hHoeffAvg jb) (by positivity)
    _ < 1 / 4 := hExpAlg.trans_lt hExpLt
  by_contra hAll; push Not at hAll
  have hGe : 1 / 4 ≤ ∫ b, F b ∂ν :=
    (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul] :
        (1 / 4 : ℝ) = ∫ _ : Fin N → Bool, (1 / 4 : ℝ) ∂ν).trans_le
      (integral_mono (integrable_const _) Integrable.of_finite hAll)
  exact absurd (hGe.trans_lt hIntLt) (lt_irrefl _)

private lemma measureReal_sub_ge_gt_of_lt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (c₁ c₂ : ℝ) (hf : AEMeasurable f μ)
    (hLt : μ.real {z | f z - c₁ < c₂} < 1 / 4) : (3 / 4 : ℝ) < μ.real {z | f z - c₁ ≥ c₂} := by
  have hm : NullMeasurableSet {z | f z - c₁ < c₂} μ :=
    (hf.sub aemeasurable_const).nullMeasurableSet_preimage measurableSet_Iio
  rw [show {z | f z - c₁ ≥ c₂} = ({z | f z - c₁ < c₂})ᶜ by ext z; simp [not_lt],
    measureReal_compl₀ hm, probReal_univ]; linarith

private lemma exists_measure_sqRisk_excess_ge_unit {α : Type*} [MeasurableSpace α]
    {ℋ : Set (α → ℝ)} (hℋmeas : ∀ h ∈ ℋ, Measurable h)
    (hℋbdd : ∀ h ∈ ℋ, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    {γ : ℝ} (hγ : 0 < γ) (hdim : fatShatteringDim γ ℋ = ⊤)
    (m : ℕ) (A : (Fin m → α × ℝ) → α → ℝ) (hAmeas : ∀ z, Measurable (A z))
    (hAem : ∀ x : Fin (8 * (m + 2)) → α, ∀ h : α → ℝ, (∀ i, h (x i) ∈ Set.Icc (0 : ℝ) 1) →
      AEMeasurable (fun z ↦ sqRisk (unitPointProb x h) (A z))
        (Measure.pi fun _ : Fin m ↦ unitPointProb x h)) :
    ∃ P : Measure (α × ℝ), IsProbabilityMeasure P ∧ (∀ᵐ p ∂P, p.snd = 0 ∨ p.snd = 1) ∧
      (∀ z, Integrable (fun p : α × ℝ ↦ (A z p.fst - p.snd) ^ 2) P) ∧
      AEMeasurable (fun z : Fin m → α × ℝ ↦ sqRisk P (A z)) (Measure.pi fun _ : Fin m ↦ P) ∧
      (3 / 4 : ℝ) < (Measure.pi fun _ : Fin m ↦ P).real
        {z : Fin m → α × ℝ | sqRisk P (A z) - sInf (sqRisk P '' ℋ) ≥ γ ^ 2 / 4} := by
  classical
  have hShat : ∃ (x : Fin (8 * (m + 2)) → α) (r : Fin (8 * (m + 2)) → ℝ)
      (hb : (Fin (8 * (m + 2)) → Bool) → α → ℝ), (∀ b, hb b ∈ ℋ) ∧
      (∀ b i, γ ≤ (if b i then (1 : ℝ) else -1) * (hb b (x i) - r i)) ∧
      (∀ b i, hb b (x i) ∈ Set.Icc (0 : ℝ) 1) := by
    have hNotLe : ¬ (fatShatteringDim γ ℋ ≤ ((8 * (m + 2) - 1 : ℕ) : ℕ∞)) := by
      rw [hdim, top_le_iff]; exact ENat.natCast_ne_top _
    rw [fatShatteringDim_le_natCast_iff] at hNotLe; push Not at hNotLe
    rcases hNotLe with ⟨S, hScard, ⟨rS, hrS⟩⟩
    let e : Fin (8 * (m + 2)) ≃ S :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans (by omega))).symm
    let x : Fin (8 * (m + 2)) → α := fun i ↦ (e i).val; let r i := rS (e i)
    have hr : ∀ b : Fin (8 * (m + 2)) → Bool, ∃ h ∈ ℋ,
        ∀ i : Fin (8 * (m + 2)), γ ≤ (if b i then (1 : ℝ) else -1) * (h (x i) - r i) := fun b ↦ by
      rcases hrS (fun s ↦ if b (e.symm s) then 1 else -1) with ⟨h, hh, hfx⟩
      exact ⟨h, hh, fun i ↦ by
        have hxi := hfx (e i); simp only [Equiv.symm_apply_apply] at hxi
        cases hb : b i <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, Units.val_neg,
          Units.val_one, Int.cast_neg, Int.cast_one] at hxi ⊢ <;> linarith⟩
    exact ⟨x, r, fun b ↦ Classical.choose (hr b), fun b ↦ (Classical.choose_spec (hr b)).left,
      fun b i ↦ (Classical.choose_spec (hr b)).right i,
      fun b i ↦ hℋbdd _ (Classical.choose_spec (hr b)).left (x i)⟩
  rcases hShat with ⟨x, r, hb, hb_mem, hb_spec, hb_bdd⟩
  rcases exists_good_coin_unitPointProb hℋmeas hγ rfl A hAmeas x r hb hb_mem hb_spec hb_bdd
    (fun b ↦ hAem x (hb b) (hb_bdd b)) with ⟨bStar, hbStar⟩
  let P := unitPointProb x (hb bStar); have hBadAEM := hAem x (hb bStar) (hb_bdd bStar)
  have hPprob := isProbabilityMeasure_unitPointProb (by omega : 0 < 8 * (m + 2)) x (hb_bdd bStar)
  exact ⟨P, hPprob, unitPointProb_ae_snd x (hb bStar),
    fun z ↦ unitPointProb_integrable (by omega : 0 < 8 * (m + 2)) x (hb bStar) (hAmeas z),
    hBadAEM, measureReal_sub_ge_gt_of_lt _ _ _ _ hBadAEM hbStar⟩

private def affineScaleEquiv {α : Type*} [MeasurableSpace α] (a W : ℝ) (hW : 0 < W) :
    (α × ℝ) ≃ᵐ (α × ℝ) where
  toFun p := (p.fst, a + W * p.snd)
  invFun p := (p.fst, (p.snd - a) / W)
  left_inv p := Prod.ext rfl (by simp [mul_div_cancel_left₀ _ hW.ne'])
  right_inv p := Prod.ext rfl (by field_simp [hW.ne']; ring)
  measurable_toFun :=
    measurable_fst.prodMk (measurable_const.add (measurable_const.mul measurable_snd))
  measurable_invFun := measurable_fst.prodMk ((measurable_snd.sub measurable_const).div_const W)

private lemma exists_measure_sqRisk_excess_ge_of_aemeasurable {α : Type*} [MeasurableSpace α]
    {a b : ℝ} (hab : a < b) {ℋ : Set (α → ℝ)} (hℋmeas : ∀ h ∈ ℋ, Measurable h)
    (hℋbdd : ∀ h ∈ ℋ, ∀ x, h x ∈ Set.Icc a b)
    {γ : ℝ} (hγ : 0 < γ) (hdim : fatShatteringDim γ ℋ = ⊤)
    (m : ℕ) (A : (Fin m → α × ℝ) → α → ℝ) (hAmeas : ∀ z, Measurable (A z))
    (hAem_rescale : ∀ (x : Fin (8 * (m + 2)) → α) (h : α → ℝ),
      (∀ i, h (x i) ∈ Set.Icc (0 : ℝ) 1) →
        AEMeasurable (fun zU : Fin m → α × ℝ ↦
          sqRisk (unitPointProb x h)
            (fun x' ↦ (A (fun i ↦ ((zU i).fst, a + (b - a) * (zU i).snd)) x' - a) / (b - a)))
          (Measure.pi fun _ : Fin m ↦ unitPointProb x h)) :
    2 * γ ≤ b - a ∧
      ∃ P : Measure (α × ℝ), IsProbabilityMeasure P ∧ (∀ᵐ p ∂P, p.snd = a ∨ p.snd = b) ∧
        (∀ z, Integrable (fun p : α × ℝ ↦ (A z p.fst - p.snd) ^ 2) P) ∧
        AEMeasurable (fun z : Fin m → α × ℝ ↦ sqRisk P (A z)) (Measure.pi fun _ : Fin m ↦ P) ∧
        (3 / 4 : ℝ) < (Measure.pi fun _ : Fin m ↦ P).real
          {z : Fin m → α × ℝ | sqRisk P (A z) - sInf (sqRisk P '' ℋ) ≥ γ ^ 2 / 4} := by
  have h2γ : 2 * γ ≤ b - a := by
    by_contra hlt; push Not at hlt
    have h0 := (fatShatteringDim_eq_zero_of_width_lt hlt hℋbdd).left
    rw [hdim] at h0; exact absurd h0 (by decide)
  refine ⟨h2γ, ?_⟩
  let W : ℝ := b - a; have hW : 0 < W := sub_pos.mpr hab; have hW2 : 0 < W ^ 2 := sq_pos_of_pos hW
  let toUnit : (α → ℝ) → (α → ℝ) := fun h x ↦ (h x - a) / W; let ℋU : Set (α → ℝ) := toUnit '' ℋ
  have hℋUmeas : ∀ h ∈ ℋU, Measurable h := by
    rintro _ ⟨h, hh, rfl⟩; exact ((hℋmeas h hh).sub measurable_const).div_const W
  have hℋUbdd : ∀ h ∈ ℋU, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨h, hh, rfl⟩ x; exact ⟨div_nonneg (by linarith [(hℋbdd h hh x).left]) hW.le,
      (div_le_one hW).mpr (by linarith [(hℋbdd h hh x).right])⟩
  let γU : ℝ := γ / W
  have hdimU : fatShatteringDim γU ℋU = ⊤ :=
    le_antisymm ((fatShatteringDim_toUnit_le hW ℋ).trans hdim.le)
      (hdim.symm.le.trans (fatShatteringDim_le_toUnit hW ℋ))
  let eΦ := affineScaleEquiv (α := α) a W hW
  let eT : (Fin m → α × ℝ) ≃ᵐ (Fin m → α × ℝ) := MeasurableEquiv.piCongrRight fun _ ↦ eΦ
  let AU : (Fin m → α × ℝ) → α → ℝ := fun zU x ↦ (A (eT zU) x - a) / W
  rcases exists_measure_sqRisk_excess_ge_unit hℋUmeas hℋUbdd (div_pos hγ hW) hdimU m AU
    (fun zU ↦ ((hAmeas _).sub measurable_const).div_const W) hAem_rescale with
    ⟨PU, hPUprob, hPUsnd, hPUint, hPUmeas, hPUgt⟩
  let P : Measure (α × ℝ) := PU.map eΦ
  have hPprob : IsProbabilityMeasure P :=
    ⟨by rw [Measure.map_apply eΦ.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hPsnd : ∀ᵐ p ∂P, p.snd = a ∨ p.snd = b :=
    eΦ.measurableEmbedding.ae_map_iff.mpr <| hPUsnd.mono fun p hp ↦ by
      rcases hp with h0 | h1
      · exact Or.inl (by simp [eΦ, affineScaleEquiv, h0])
      · exact Or.inr (by simp [eΦ, affineScaleEquiv, h1, W])
  have hPint : ∀ z, Integrable (fun p : α × ℝ ↦ (A z p.fst - p.snd) ^ 2) P := fun z ↦ by
    let zU := eT.symm z; have hzEq : eT zU = z := eT.apply_symm_apply z
    refine (integrable_map_measure (((hAmeas z).comp measurable_fst).sub
      measurable_snd |>.pow_const 2).aestronglyMeasurable eΦ.measurable.aemeasurable).mpr ?_
    refine ((hPUint zU).const_mul (W ^ 2)).congr (ae_of_all _ fun p ↦ ?_)
    dsimp [AU, eT, eΦ, affineScaleEquiv] at *; rw [hzEq]; field_simp [hW.ne']; ring
  have hPiMap : Measure.pi (fun _ : Fin m ↦ P) = (Measure.pi fun _ : Fin m ↦ PU).map eT :=
    pi_map_comp_eq PU eΦ.measurable
  have hSqRiskScale : ∀ (f : α → ℝ), Measurable f →
      sqRisk P f = W ^ 2 * sqRisk PU (fun x ↦ (f x - a) / W) := fun f hf ↦ by
    rw [sqRisk_def, sqRisk_def, integral_map (f := fun p : α × ℝ ↦ (f p.fst - p.snd) ^ 2)
        eΦ.measurable.aemeasurable
        (((hf.comp measurable_fst).sub measurable_snd).pow_const 2).aestronglyMeasurable,
      ← integral_const_mul]
    congr 1; ext p; dsimp [eΦ, affineScaleEquiv]; field_simp [hW.ne']; ring
  have hInfScale : sInf (sqRisk P '' ℋ) = W ^ 2 * sInf (sqRisk PU '' ℋU) := by
    by_cases hℋne : ℋ.Nonempty
    · refine sInf_sqRisk_mul_eq hW2 P PU (hℋne.image toUnit) ?_; ext y; constructor
      · rintro ⟨h, hh, rfl⟩
        exact ⟨sqRisk PU (toUnit h), ⟨toUnit h, ⟨h, hh, rfl⟩, rfl⟩,
          (hSqRiskScale h (hℋmeas h hh)).symm⟩
      · rintro ⟨_, ⟨_, ⟨h, hh, rfl⟩, rfl⟩, rfl⟩; exact ⟨h, hh, hSqRiskScale h (hℋmeas h hh)⟩
    · simp [ℋU, Set.not_nonempty_iff_eq_empty.mp hℋne]
  have hAEMeas : AEMeasurable (fun z : Fin m → α × ℝ ↦ sqRisk P (A z))
      (Measure.pi fun _ : Fin m ↦ P) := by
    rw [hPiMap, eT.measurableEmbedding.aemeasurable_map_iff]
    change AEMeasurable (fun zU : Fin m → α × ℝ ↦ sqRisk P (A (eT zU)))
      (Measure.pi fun _ : Fin m ↦ PU)
    rw [show (fun zU : Fin m → α × ℝ ↦ sqRisk P (A (eT zU))) =
      fun zU ↦ W ^ 2 * sqRisk PU (AU zU) from funext fun zU ↦ hSqRiskScale (A (eT zU)) (hAmeas _)]
    exact hPUmeas.const_mul (W ^ 2)
  refine ⟨P, hPprob, hPsnd, hPint, hAEMeas, ?_⟩
  let B : Set (Fin m → α × ℝ) := {z | sqRisk P (A z) - sInf (sqRisk P '' ℋ) ≥ γ ^ 2 / 4}
  let BU : Set (Fin m → α × ℝ) := {zU | sqRisk PU (AU zU) - sInf (sqRisk PU '' ℋU) ≥ γU ^ 2 / 4}
  have hBmeas : NullMeasurableSet B (Measure.pi fun _ : Fin m ↦ P) :=
    (hAEMeas.sub aemeasurable_const).nullMeasurableSet_preimage measurableSet_Ici
  have hPre : BU ⊆ eT ⁻¹' B := fun zU hzU ↦ by
    change sqRisk P (A (eT zU)) - sInf (sqRisk P '' ℋ) ≥ γ ^ 2 / 4
    rw [hSqRiskScale (A (eT zU)) (hAmeas _), hInfScale, ← mul_sub,
      ← show W ^ 2 * (γU ^ 2 / 4) = γ ^ 2 / 4 by dsimp [γU]; field_simp [hW.ne']]
    exact mul_le_mul_of_nonneg_left hzU hW2.le
  rw [hPiMap] at hBmeas
  rw [hPiMap, Measure.real_def, Measure.map_apply₀ eT.measurable.aemeasurable hBmeas]
  exact hPUgt.trans_le (measureReal_mono hPre (measure_ne_top (Measure.pi fun _ : Fin m ↦ PU) _))

/-- **Bartlett–Long distribution-free lower bound**: if $(\alpha, \mathcal{A})$ has measurable
singletons, $\mathcal{H} \subseteq [a, b]^\alpha$ ($a < b$, $W = b - a$) consists of measurable
functions, and $\mathrm{fat}_\gamma(\mathcal{H}) = \infty$ for some $\gamma > 0$, then
$2\gamma \le W$ and for every $m \in \mathbb{N}$ and every measurable learner $A$, there exists a
probability measure $P$ supported on $\alpha \times \{a, b\}$ such that $z \mapsto
\mathcal{E}_P(A(z))$ is $P^{\otimes m}$-a.e. measurable and attains excess risk
$\ge \gamma^2 / 4$ with probability $> 3 / 4$. -/
theorem exists_measure_sqRisk_excess_ge_of_fatShatteringDim_eq_top {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {a b : ℝ} (hab : a < b) {ℋ : Set (α → ℝ)}
    (hℋmeas : ∀ h ∈ ℋ, Measurable h) (hℋbdd : ∀ h ∈ ℋ, ∀ x, h x ∈ Set.Icc a b)
    {γ : ℝ} (hγ : 0 < γ) (hdim : fatShatteringDim γ ℋ = ⊤)
    (m : ℕ) (A : (Fin m → α × ℝ) → α → ℝ) (hAmeas : ∀ z, Measurable (A z)) :
    2 * γ ≤ b - a ∧
      ∃ P : Measure (α × ℝ), IsProbabilityMeasure P ∧ (∀ᵐ p ∂P, p.snd = a ∨ p.snd = b) ∧
        (∀ z, Integrable (fun p : α × ℝ ↦ (A z p.fst - p.snd) ^ 2) P) ∧
        AEMeasurable (fun z : Fin m → α × ℝ ↦ sqRisk P (A z)) (Measure.pi fun _ : Fin m ↦ P) ∧
        (3 / 4 : ℝ) < (Measure.pi fun _ : Fin m ↦ P).real
          {z : Fin m → α × ℝ | sqRisk P (A z) - sInf (sqRisk P '' ℋ) ≥ γ ^ 2 / 4} :=
  exists_measure_sqRisk_excess_ge_of_aemeasurable hab hℋmeas hℋbdd hγ hdim m A hAmeas
    fun x _ hbdd ↦ aemeasurable_pi_unitPointProb (by omega) x hbdd _

/-- If $\mathcal{H} \subseteq [a, b]^\alpha$ ($a < b$) consists of measurable functions and
$\mathrm{fat}_\gamma(\mathcal{H}) = \infty$ for some $\gamma > 0$, then $\mathcal{H}$ is not
agnostic PAC learnable (neither properly nor improperly) with squared loss on $[a, b]$. -/
theorem not_isAgnosticPACLearnableOn_of_fatShatteringDim_eq_top {α : Type*} [MeasurableSpace α]
    {a b : ℝ} (hab : a < b) {ℋ : Set (α → ℝ)} (hℋmeas : ∀ h ∈ ℋ, Measurable h)
    (hℋbdd : ∀ h ∈ ℋ, ∀ x, h x ∈ Set.Icc a b)
    {γ : ℝ} (hγ : 0 < γ) (hdim : fatShatteringDim γ ℋ = ⊤) :
    ¬ IsAgnosticPACLearnableOn a b ℋ := by
  intro hlearn
  rcases hlearn (γ ^ 2 / 8) (by positivity) (1 / 4) ⟨by norm_num, by norm_num⟩ with
    ⟨m, A, hAm, hApac⟩
  have hW : 0 < b - a := sub_pos.mpr hab
  let eΦ := affineScaleEquiv (α := α) a (b - a) hW
  let eT : (Fin m → α × ℝ) ≃ᵐ (Fin m → α × ℝ) := MeasurableEquiv.piCongrRight fun _ ↦ eΦ
  have hAem_rescale : ∀ (x : Fin (8 * (m + 2)) → α) (h : α → ℝ),
      (∀ i, h (x i) ∈ Set.Icc (0 : ℝ) 1) →
        AEMeasurable (fun zU : Fin m → α × ℝ ↦
          sqRisk (unitPointProb x h)
            (fun x' ↦ (A (fun i ↦ ((zU i).fst, a + (b - a) * (zU i).snd)) x' - a) / (b - a)))
          (Measure.pi fun _ : Fin m ↦ unitPointProb x h) := fun x h hbdd ↦ by
    let PU := unitPointProb x h; let P := PU.map eΦ
    have := isProbabilityMeasure_unitPointProb (by omega : 0 < 8 * (m + 2)) x hbdd
    have hPprob : IsProbabilityMeasure P :=
      ⟨by rw [Measure.map_apply eΦ.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hPyIcc : ∀ᵐ p ∂P, p.snd ∈ Set.Icc a b :=
      eΦ.measurableEmbedding.ae_map_iff.mpr <| (unitPointProb_ae_snd x h).mono fun p hp ↦ by
        rcases hp with hp | hp <;> simp [eΦ, affineScaleEquiv, hp, hab.le]
    have hAemP := (hApac P hPyIcc).left
    rw [pi_map_comp_eq PU eΦ.measurable] at hAemP
    change AEMeasurable (fun z ↦ sqRisk P (A z)) ((Measure.pi fun _ ↦ PU).map eT) at hAemP
    rw [eT.measurableEmbedding.aemeasurable_map_iff] at hAemP
    have hSq : ∀ zU : Fin m → α × ℝ, sqRisk PU
        (fun x' ↦ (A (fun i ↦ ((zU i).fst, a + (b - a) * (zU i).snd)) x' - a) / (b - a)) =
        (b - a)⁻¹ ^ 2 * sqRisk P (A (eT zU)) := fun zU ↦ by
      rw [sqRisk_def, sqRisk_def, integral_map (f := fun p : α × ℝ ↦ (A (eT zU) p.fst - p.snd) ^ 2)
        eΦ.measurable.aemeasurable
        ((((hAm _).comp measurable_fst).sub measurable_snd).pow_const 2).aestronglyMeasurable,
        ← integral_const_mul]
      have heT : eT zU = fun i ↦ eΦ (zU i) := rfl
      congr 1; ext p; rw [heT]; dsimp [eΦ, affineScaleEquiv]; field_simp [hW.ne']; ring
    rw [show (fun zU : Fin m → α × ℝ ↦ sqRisk PU (fun x' ↦
        (A (fun i ↦ ((zU i).fst, a + (b - a) * (zU i).snd)) x' - a) / (b - a))) =
      fun zU ↦ (b - a)⁻¹ ^ 2 * sqRisk P (A (eT zU)) from funext hSq]
    exact hAemP.const_mul _
  rcases exists_measure_sqRisk_excess_ge_of_aemeasurable hab hℋmeas hℋbdd hγ hdim m A hAm
    hAem_rescale with ⟨_, P, hPprob, hPsnd, _, _, hPgt⟩
  have hAP := hApac P (hPsnd.mono fun p hp ↦ by
    rcases hp with rfl | rfl <;> [exact ⟨le_rfl, hab.le⟩; exact ⟨hab.le, le_rfl⟩])
  let μ := Measure.pi fun _ : Fin m ↦ P
  have hBmeas : NullMeasurableSet {z | sqRisk P (A z) - sInf (sqRisk P '' ℋ) ≥ γ ^ 2 / 4} μ :=
    (hAP.left.sub aemeasurable_const).nullMeasurableSet_preimage measurableSet_Ici
  have hSubCompl : {z | Integrable (fun p : α × ℝ ↦ (A z p.fst - p.snd) ^ 2) P ∧
      sqRisk P (A z) ≤ sInf (sqRisk P '' ℋ) + γ ^ 2 / 8} ⊆
      ({z | sqRisk P (A z) - sInf (sqRisk P '' ℋ) ≥ γ ^ 2 / 4})ᶜ := fun z hzG hzB ↦ by
    have h1 : sqRisk P (A z) ≤ sInf (sqRisk P '' ℋ) + γ ^ 2 / 8 := hzG.right
    have h2 : sqRisk P (A z) - sInf (sqRisk P '' ℋ) ≥ γ ^ 2 / 4 := hzB
    linarith [sq_pos_of_pos hγ]
  have hLeCompl := measureReal_mono hSubCompl (measure_ne_top μ _)
  rw [measureReal_compl₀ hBmeas, probReal_univ] at hLeCompl; linarith [hAP.right]

/-- **Bartlett–Long–Kleer–Simon characterization theorem**: for nonempty measurable
$\mathcal{H} \subseteq [a, b]^\alpha$ ($a < b$) admitting a countable pointwise-dense subclass,
proper/improper agnostic PAC learnability and finiteness of primal and dual fat-shattering
dimensions at all positive scales $\gamma > 0$ are all equivalent. -/
theorem isProperlyAgnosticPACLearnableOn_tfae {α : Type*} [MeasurableSpace α] {a b : ℝ}
    (hab : a < b) {ℋ : Set (α → ℝ)} (hℋne : ℋ.Nonempty) (hℋmeas : ∀ h ∈ ℋ, Measurable h)
    (hℋbdd : ∀ h ∈ ℋ, ∀ x, h x ∈ Set.Icc a b)
    (hℋsep : HasCountablePointwiseDense ℋ) :
    List.TFAE [
      IsProperlyAgnosticPACLearnableOn a b ℋ, IsAgnosticPACLearnableOn a b ℋ,
      ∀ γ > 0, fatShatteringDim γ ℋ < ⊤, ∀ γ > 0, supFatShatteringDim γ ℋ < ⊤,
      ∀ γ > 0, fatShatteringDim γ (dualClass ℋ) < ⊤,
      ∀ γ > 0, supFatShatteringDim γ (dualClass ℋ) < ⊤] := by
  tfae_have 1 → 2 := fun h ↦ h.toIsAgnosticPACLearnableOn
  tfae_have 2 → 3 := fun h γ hγ ↦ by
    by_contra hNot; rw [not_lt_top_iff] at hNot
    exact not_isAgnosticPACLearnableOn_of_fatShatteringDim_eq_top hab hℋmeas hℋbdd hγ hNot h
  tfae_have 3 → 1 :=
    isProperlyAgnosticPACLearnableOn_of_forall_fatShatteringDim_lt_top hab hℋne hℋmeas hℋbdd hℋsep
  tfae_have 3 ↔ 4 := (supFatShatteringDim_lt_top_iff_fatShatteringDim_lt_top ℋ).symm
  tfae_have 3 ↔ 5 := fatShatteringDim_dualClass_lt_top_iff hℋbdd
  tfae_have 4 ↔ 6 := supFatShatteringDim_dualClass_lt_top_iff hℋbdd
  tfae_finish

/-- Explicit ceiling sample-complexity statement from the characterization theorem on $[0, 1]$: when
$\mathrm{fat}_{\varepsilon/9}(\mathcal{H}) = d < \infty$, taking
$m = \lceil \frac{180^2}{\varepsilon^2}(48 d \ln^2(720 / \varepsilon) + 2 \ln(2 / \delta) + 1)
\rceil_+$ suffices for a proper $(\varepsilon, \delta)$-agnostic PAC learner on $[0, 1]$. -/
theorem exists_proper_agnosticPACLearner_ceil_of_fatShatteringDim_eq {α : Type*} [MeasurableSpace α]
    {ℋ : Set (α → ℝ)} (hℋne : ℋ.Nonempty) (hℋmeas : ∀ h ∈ ℋ, Measurable h)
    (hℋbdd : ∀ h ∈ ℋ, ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (hℋsep : HasCountablePointwiseDense ℋ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {d : ℕ} (hdim : fatShatteringDim (ε / 9) ℋ = (d : ℕ∞)) :
    let m : ℕ := Nat.ceil (180 ^ 2 / ε ^ 2 *
      (48 * (d : ℝ) * (Real.log (720 / ε)) ^ 2 + 2 * Real.log (2 / δ) + 1))
    ∃ A : (Fin m → α × ℝ) → α → ℝ, IsProperAgnosticPACLearner 0 1 ℋ ε δ A :=
  exists_proper_agnosticPACLearner_of_fatShatteringDim_le hℋne hℋmeas hℋbdd hℋsep hε0 hε1 hδ0 hδ1
    hdim.le (Nat.le_ceil _)

example : IsProperlyAgnosticPACLearnable ({fun _ : ℝ ↦ (0 : ℝ)}) ∧
    (∀ γ > 0, fatShatteringDim γ ({fun _ : ℝ ↦ (0 : ℝ)}) < ⊤) ∧
    (∀ γ > 0, fatShatteringDim γ (dualClass ({fun _ : ℝ ↦ (0 : ℝ)})) < ⊤) := by
  have hfat : ∀ γ > 0, fatShatteringDim γ ({fun _ : ℝ ↦ (0 : ℝ)} : Set (ℝ → ℝ)) < ⊤ :=
    fun γ hγ ↦ by rw [fatShatteringDim_singleton_of_pos _ hγ]; exact bot_lt_top
  have htfae := isProperlyAgnosticPACLearnableOn_tfae (α := ℝ) (a := 0) (b := 1)
    (ℋ := {fun _ : ℝ ↦ (0 : ℝ)}) (by norm_num) (Set.singleton_nonempty _)
    (by rintro _ rfl; exact measurable_const) (by rintro _ rfl _; simp)
    (HasCountablePointwiseDense.of_countable (Set.countable_singleton _))
  exact ⟨(htfae.out 3 1).mp hfat, hfat, (htfae.out 3 5).mp hfat⟩

end LowerBoundAndCharacterization

end PaperLib.ProbabilityTheory
