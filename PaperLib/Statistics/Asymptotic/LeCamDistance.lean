/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Coupling.ProductTV
public import PaperLib.Probability.Decision.BlackwellComparison

import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.CompNotation

/-!
# Le Cam Deficiency and Le Cam Distance Between Statistical Experiments

This module formalizes Lucien Le Cam's one-sided deficiency $\delta(P, Q)$ and symmetric Le Cam
distance $\Delta_{\mathrm{LC}}(P, Q)$ between Markov statistical experiments $P : \mathrm{Kernel}\;
\Theta\; \mathcal{X}$ and $Q : \mathrm{Kernel}\; \Theta\; \mathcal{Y}$ sharing a common
parameter space $\Theta$, measured in the probability-scale total-variation distance
`ProbabilityTheory.probTvDist`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

1. **Deficiency and Le Cam distance**: `PaperLib.ProbabilityTheory.leCamDeficiency` and
   `PaperLib.ProbabilityTheory.leCamDistance` on general measurable spaces, with nonnegativity,
   unit upper bound, symmetry, vanishing under `ProbabilityTheory.IsBlackwellSufficient` /
   `ProbabilityTheory.IsBlackwellEquivalent`, kernel witnessing, and the triangle inequality.
2. **Data processing and same-space bounds**: contraction under post-composition by Markov kernels
   and deterministic measurable maps, plus the same-space upper bound
   $\Delta_{\mathrm{LC}}(P, Q) \le \sup_{\theta} d_{\mathrm{TV}}(P_\theta, Q_\theta)$.
3. **Binary experiments and witnesses**: `PaperLib.ProbabilityTheory.binaryExperiment` packaging a
   pair of measures $(P, Q)$ as a Markov kernel on `Bool`, yielding the binary same-space bound:
   `leCamDistance` between `(P, Q)` and `(P', Q')` is at most
   `max (probTvDist P P') (probTvDist Q Q')`, two-sided Markov-kernel approximation bounds, and
   exact witness separation on `Bool`.

## Main definitions

* `PaperLib.ProbabilityTheory.leCamDeficiency`: one-sided Le Cam deficiency between statistical
  experiments.
* `PaperLib.ProbabilityTheory.leCamDistance`: symmetric Le Cam distance between statistical
  experiments.
* `PaperLib.ProbabilityTheory.binaryExperiment`: binary statistical experiment on `Bool` from a
  pair of measures.

## Main results

* `PaperLib.ProbabilityTheory.leCamDeficiency_eq_sInf_of_exists`,
  `PaperLib.ProbabilityTheory.leCamDeficiency_eq_one_of_not_exists`,
  `PaperLib.ProbabilityTheory.leCamDeficiency_nonneg`,
  `PaperLib.ProbabilityTheory.leCamDeficiency_le_one`,
  `PaperLib.ProbabilityTheory.leCamDeficiency_self`,
  `PaperLib.ProbabilityTheory.leCamDeficiency_le_of_isMarkovKernel`,
  `PaperLib.ProbabilityTheory.leCamDeficiency_le_of_isMarkovKernel_forall`,
  `PaperLib.ProbabilityTheory.leCamDeficiency_eq_zero_of_isBlackwellSufficient`,
  `PaperLib.ProbabilityTheory.leCamDeficiency_triangle`,
  `PaperLib.ProbabilityTheory.leCamDeficiency_comp_right_le`,
  `PaperLib.ProbabilityTheory.leCamDeficiency_le_comp_left`,
  `PaperLib.ProbabilityTheory.leCamDeficiency_map_right_le`,
  `PaperLib.ProbabilityTheory.leCamDeficiency_le_map_left`,
  `PaperLib.ProbabilityTheory.leCamDeficiency_le_iSup_probTvDist`: Le Cam deficiency and its
  metric/DPI API.
* `PaperLib.ProbabilityTheory.leCamDistance_nonneg`,
  `PaperLib.ProbabilityTheory.leCamDistance_le_one`,
  `PaperLib.ProbabilityTheory.leCamDistance_self`, `PaperLib.ProbabilityTheory.leCamDistance_comm`,
  `PaperLib.ProbabilityTheory.leCamDistance_eq_zero_of_isBlackwellEquivalent`,
  `PaperLib.ProbabilityTheory.leCamDistance_triangle`,
  `PaperLib.ProbabilityTheory.leCamDistance_le_iSup_probTvDist`: symmetric Le Cam distance.
* `PaperLib.ProbabilityTheory.binaryExperiment_apply`,
  `PaperLib.ProbabilityTheory.instIsMarkovKernelBinaryExperiment`,
  `PaperLib.ProbabilityTheory.comp_binaryExperiment_false`,
  `PaperLib.ProbabilityTheory.comp_binaryExperiment_true`,
  `PaperLib.ProbabilityTheory.leCamDeficiency_binaryExperiment_le`,
  `PaperLib.ProbabilityTheory.leCamDistance_binaryExperiment_le_max`,
  `PaperLib.ProbabilityTheory.leCamDistance_binaryExperiment_le_of_kernels`,
  `PaperLib.ProbabilityTheory.leCamDistance_id_const_bool`: binary experiment specialization and
  exact `Bool` separation witness.

## References

* L. Le Cam, *Asymptotic Methods in Statistical Decision Theory*, Springer Series in Statistics,
  Springer, 1986 (`doi:10.1007/978-1-4612-4946-7`).
* L. Le Cam and G. L. Yang, *Asymptotics in Statistics: Some Basic Concepts*, Springer, 1990.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998
  (`doi:10.1017/cbo9780511802256`, `ISBN 978-0-521-78450-4`).
-/

public section

noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### Le Cam deficiency and symmetric distance -/

section LeCamDef

variable {Θ X Y Z : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z]

private lemma nonempty_markovKernel_range (P : Kernel Θ X) (Q : Kernel Θ Y)
    (hK : ∃ K : Kernel X Y, IsMarkovKernel K) :
    (Set.range fun K : {K : Kernel X Y // IsMarkovKernel K} ↦
      ⨆ θ : Θ, probTvDist ((K.1 ∘ₖ P) θ) (Q θ)).Nonempty := by
  obtain ⟨K, hKm⟩ := hK
  exact ⟨_, ⟨⟨K, hKm⟩, rfl⟩⟩

omit [MeasurableSpace Θ] in
private lemma iSup_probTvDist_nonneg (f g : Θ → Measure Y) :
    0 ≤ ⨆ θ : Θ, probTvDist (f θ) (g θ) := by
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · simp
  · by_cases hb : BddAbove (Set.range fun θ : Θ ↦ probTvDist (f θ) (g θ))
    · exact le_ciSup_of_le hb hΘ.some (probTvDist_nonneg _ _)
    · rw [Real.iSup_of_not_bddAbove hb]

private lemma bddBelow_markovKernel_range (P : Kernel Θ X) (Q : Kernel Θ Y) :
    BddBelow (Set.range fun K : {K : Kernel X Y // IsMarkovKernel K} ↦
      ⨆ θ : Θ, probTvDist ((K.1 ∘ₖ P) θ) (Q θ)) :=
  ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ iSup_probTvDist_nonneg _ _⟩

omit [MeasurableSpace Θ] in
private lemma bddAbove_probTvDist (f g : Θ → Measure Y)
    [∀ θ, IsProbabilityMeasure (f θ)] [∀ θ, IsProbabilityMeasure (g θ)] :
    BddAbove (Set.range fun θ : Θ ↦ probTvDist (f θ) (g θ)) :=
  ⟨1, by rintro _ ⟨θ, rfl⟩; exact probTvDist_le_one _ _⟩

omit [MeasurableSpace Θ] in
private lemma iSup_probTvDist_le_one (f g : Θ → Measure Y)
    [∀ θ, IsProbabilityMeasure (f θ)] [∀ θ, IsProbabilityMeasure (g θ)] :
    ⨆ θ : Θ, probTvDist (f θ) (g θ) ≤ 1 := by
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · simp
  · exact ciSup_le fun θ ↦ probTvDist_le_one (f θ) (g θ)

/-- **Le Cam deficiency** $\delta(P, Q)$ of a statistical experiment `P : Kernel Θ X` relative to
`Q : Kernel Θ Y`: the infimum over Markov garbling kernels `K : Kernel X Y` of the supremum over
`θ : Θ` of the probability-scale total-variation distance `probTvDist ((K ∘ₖ P) θ) (Q θ)`. Takes
the boundary value `1` when no Markov kernel `Kernel X Y` exists (i.e., `X` is nonempty and `Y` is
empty). -/
def leCamDeficiency (P : Kernel Θ X) (Q : Kernel Θ Y) : ℝ :=
  @ite _ (∃ K : Kernel X Y, IsMarkovKernel K) (Classical.propDecidable _)
    (sInf (Set.range fun K : {K : Kernel X Y // IsMarkovKernel K} ↦
      ⨆ θ : Θ, probTvDist ((K.1 ∘ₖ P) θ) (Q θ)))
    1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.leCamDeficiency`. -/
theorem leCamDeficiency_def (P : Kernel Θ X) (Q : Kernel Θ Y) :
    leCamDeficiency P Q =
      @ite _ (∃ K : Kernel X Y, IsMarkovKernel K) (Classical.propDecidable _)
        (sInf (Set.range fun K : {K : Kernel X Y // IsMarkovKernel K} ↦
          ⨆ θ : Θ, probTvDist ((K.1 ∘ₖ P) θ) (Q θ)))
        1 := by rfl

/-- Infimum evaluation of `leCamDeficiency` when a Markov kernel `Kernel X Y` exists. -/
theorem leCamDeficiency_eq_sInf_of_exists (P : Kernel Θ X) (Q : Kernel Θ Y)
    (h : ∃ K : Kernel X Y, IsMarkovKernel K) :
    leCamDeficiency P Q =
      sInf (Set.range fun K : {K : Kernel X Y // IsMarkovKernel K} ↦
        ⨆ θ : Θ, probTvDist ((K.1 ∘ₖ P) θ) (Q θ)) := by
  simp [leCamDeficiency_def, h]

/-- Boundary evaluation of `leCamDeficiency` when no Markov kernel `Kernel X Y` exists. -/
theorem leCamDeficiency_eq_one_of_not_exists (P : Kernel Θ X) (Q : Kernel Θ Y)
    (h : ¬ ∃ K : Kernel X Y, IsMarkovKernel K) :
    leCamDeficiency P Q = 1 := by
  simp [leCamDeficiency_def, h]

/-- **Symmetric Le Cam distance** $\Delta_{\mathrm{LC}}(P, Q) = \max\{\delta(P, Q), \delta(Q, P)\}$
between two statistical experiments `P : Kernel Θ X` and `Q : Kernel Θ Y`. -/
def leCamDistance (P : Kernel Θ X) (Q : Kernel Θ Y) : ℝ :=
  max (leCamDeficiency P Q) (leCamDeficiency Q P)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.leCamDistance`. -/
theorem leCamDistance_def (P : Kernel Θ X) (Q : Kernel Θ Y) :
    leCamDistance P Q = max (leCamDeficiency P Q) (leCamDeficiency Q P) := by rfl

/-- Le Cam deficiency is always nonnegative. -/
theorem leCamDeficiency_nonneg (P : Kernel Θ X) (Q : Kernel Θ Y) :
    0 ≤ leCamDeficiency P Q := by
  rw [leCamDeficiency_def]
  split_ifs with hK
  · refine le_csInf (nonempty_markovKernel_range P Q hK) ?_
    rintro _ ⟨K, rfl⟩
    exact iSup_probTvDist_nonneg _ _
  · exact zero_le_one

/-- For Markov experiments `P` and `Q`, the Le Cam deficiency is at most `1`. -/
theorem leCamDeficiency_le_one (P : Kernel Θ X) (Q : Kernel Θ Y)
    [IsMarkovKernel P] [IsMarkovKernel Q] :
    leCamDeficiency P Q ≤ 1 := by
  by_cases hK : ∃ K : Kernel X Y, IsMarkovKernel K
  · obtain ⟨K₀, hK₀⟩ := hK
    have : IsMarkovKernel K₀ := hK₀
    rw [leCamDeficiency_eq_sInf_of_exists P Q ⟨K₀, hK₀⟩]
    exact (csInf_le (bddBelow_markovKernel_range P Q) ⟨⟨K₀, hK₀⟩, rfl⟩).trans
      (iSup_probTvDist_le_one _ _)
  · rw [leCamDeficiency_eq_one_of_not_exists P Q hK]

/-- Every Markov kernel `K : Kernel X Y` witnesses an upper bound on `leCamDeficiency P Q`. -/
theorem leCamDeficiency_le_of_isMarkovKernel (P : Kernel Θ X) (Q : Kernel Θ Y)
    (K : Kernel X Y) [hK : IsMarkovKernel K] :
    leCamDeficiency P Q ≤ ⨆ θ : Θ, probTvDist ((K ∘ₖ P) θ) (Q θ) := by
  rw [leCamDeficiency_eq_sInf_of_exists P Q ⟨K, hK⟩]
  exact csInf_le (bddBelow_markovKernel_range P Q) ⟨⟨K, hK⟩, rfl⟩

/-- Pointwise variant of `leCamDeficiency_le_of_isMarkovKernel` for a bounded family of
total-variation discrepancies. -/
theorem leCamDeficiency_le_of_isMarkovKernel_forall (P : Kernel Θ X) (Q : Kernel Θ Y)
    (K : Kernel X Y) [IsMarkovKernel K] {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ θ : Θ, probTvDist ((K ∘ₖ P) θ) (Q θ) ≤ c) :
    leCamDeficiency P Q ≤ c := by
  refine (leCamDeficiency_le_of_isMarkovKernel P Q K).trans ?_
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · simpa using hc
  · exact ciSup_le hbound

/-- Le Cam deficiency of an experiment relative to itself is zero. -/
@[simp, grind =]
theorem leCamDeficiency_self (P : Kernel Θ X) : leCamDeficiency P P = 0 := by
  refine le_antisymm ?_ (leCamDeficiency_nonneg P P)
  refine (leCamDeficiency_le_of_isMarkovKernel P P Kernel.id).trans ?_
  simp [Kernel.id_comp]

/-- If `P` is Blackwell sufficient for `Q`, then `leCamDeficiency P Q = 0`. -/
theorem leCamDeficiency_eq_zero_of_isBlackwellSufficient {P : Kernel Θ X} {Q : Kernel Θ Y}
    (h : IsBlackwellSufficient P Q) : leCamDeficiency P Q = 0 := by
  rcases isBlackwellSufficient_iff.mp h with ⟨K, hK, rfl⟩
  refine le_antisymm ?_ (leCamDeficiency_nonneg P (K ∘ₖ P))
  refine (leCamDeficiency_le_of_isMarkovKernel P (K ∘ₖ P) K).trans ?_
  simp

/-- Symmetric Le Cam distance is always nonnegative. -/
theorem leCamDistance_nonneg (P : Kernel Θ X) (Q : Kernel Θ Y) :
    0 ≤ leCamDistance P Q := by
  rw [leCamDistance_def]
  exact le_max_of_le_left (leCamDeficiency_nonneg P Q)

/-- For Markov experiments `P` and `Q`, the symmetric Le Cam distance is at most `1`. -/
theorem leCamDistance_le_one (P : Kernel Θ X) (Q : Kernel Θ Y)
    [IsMarkovKernel P] [IsMarkovKernel Q] :
    leCamDistance P Q ≤ 1 := by
  rw [leCamDistance_def]
  exact max_le (leCamDeficiency_le_one P Q) (leCamDeficiency_le_one Q P)

/-- Symmetric Le Cam distance from an experiment to itself is zero. -/
@[simp, grind =]
theorem leCamDistance_self (P : Kernel Θ X) : leCamDistance P P = 0 := by
  simp [leCamDistance_def]

/-- Symmetry of Le Cam distance. -/
theorem leCamDistance_comm (P : Kernel Θ X) (Q : Kernel Θ Y) :
    leCamDistance P Q = leCamDistance Q P := by
  rw [leCamDistance_def, leCamDistance_def, max_comm]

/-- Blackwell equivalent experiments have zero Le Cam distance. -/
theorem leCamDistance_eq_zero_of_isBlackwellEquivalent {P : Kernel Θ X} {Q : Kernel Θ Y}
    (h : IsBlackwellEquivalent P Q) : leCamDistance P Q = 0 := by
  rw [leCamDistance_def, leCamDeficiency_eq_zero_of_isBlackwellSufficient h.sufficient_left,
    leCamDeficiency_eq_zero_of_isBlackwellSufficient h.sufficient_right, max_self]

private lemma leCamDeficiency_triangle_of_exists (P : Kernel Θ X) (Q : Kernel Θ Y)
    (R : Kernel Θ Z) [IsMarkovKernel P] [IsMarkovKernel Q] [IsMarkovKernel R]
    (hPQ : ∃ K₁ : Kernel X Y, IsMarkovKernel K₁)
    (hQR : ∃ K₂ : Kernel Y Z, IsMarkovKernel K₂) :
    leCamDeficiency P R ≤ leCamDeficiency P Q + leCamDeficiency Q R := by
  -- Step 1: Bound `leCamDeficiency P R` for every pair of Markov kernels `K₁` and `K₂`.
  have h_add : ∀ (K₁ : {K : Kernel X Y // IsMarkovKernel K})
      (K₂ : {K : Kernel Y Z // IsMarkovKernel K}),
      leCamDeficiency P R ≤
        (⨆ θ : Θ, probTvDist ((K₁.1 ∘ₖ P) θ) (Q θ)) +
        (⨆ θ : Θ, probTvDist ((K₂.1 ∘ₖ Q) θ) (R θ)) := by
    intro K₁ K₂
    have : IsMarkovKernel K₁.1 := K₁.2
    have : IsMarkovKernel K₂.1 := K₂.2
    refine (leCamDeficiency_le_of_isMarkovKernel P R (K₂.1 ∘ₖ K₁.1)).trans ?_
    rcases isEmpty_or_nonempty Θ with hΘ | hΘ
    · simp
    · refine ciSup_le fun θ ↦ ?_
      have : IsProbabilityMeasure (K₂.1 ∘ₘ Q θ) := by
        rw [← Kernel.comp_apply]
        exact inferInstance
      have h1 : probTvDist (((K₂.1 ∘ₖ K₁.1) ∘ₖ P) θ) (R θ) ≤
          probTvDist (K₂.1 ∘ₘ ((K₁.1 ∘ₖ P) θ)) (K₂.1 ∘ₘ (Q θ)) +
            probTvDist ((K₂.1 ∘ₖ Q) θ) (R θ) := by
        rw [Kernel.comp_assoc, Kernel.comp_apply, Kernel.comp_apply]
        exact probTvDist_triangle _ _ _
      have h2 : probTvDist (K₂.1 ∘ₘ ((K₁.1 ∘ₖ P) θ)) (K₂.1 ∘ₘ (Q θ)) ≤
          probTvDist ((K₁.1 ∘ₖ P) θ) (Q θ) :=
        probTvDist_comp_le K₂.1 ((K₁.1 ∘ₖ P) θ) (Q θ)
      exact h1.trans (add_le_add (h2.trans (le_ciSup (bddAbove_probTvDist _ _) θ))
        (le_ciSup (bddAbove_probTvDist _ _) θ))
  -- Step 2: Take the infimum over `K₂` to isolate `leCamDeficiency Q R`.
  have h_right : ∀ K₁ : {K : Kernel X Y // IsMarkovKernel K},
      leCamDeficiency P R - (⨆ θ : Θ, probTvDist ((K₁.1 ∘ₖ P) θ) (Q θ)) ≤
        leCamDeficiency Q R := by
    intro K₁
    rw [leCamDeficiency_eq_sInf_of_exists Q R hQR]
    refine le_csInf (nonempty_markovKernel_range Q R hQR) ?_
    rintro _ ⟨K₂, rfl⟩
    exact sub_le_iff_le_add'.mpr (h_add K₁ K₂)
  -- Step 3: Take the infimum over `K₁` to isolate `leCamDeficiency P Q`.
  have h_left : leCamDeficiency P R - leCamDeficiency Q R ≤ leCamDeficiency P Q := by
    rw [leCamDeficiency_eq_sInf_of_exists P Q hPQ]
    refine le_csInf (nonempty_markovKernel_range P Q hPQ) ?_
    rintro _ ⟨K₁, rfl⟩
    exact sub_le_comm.mp (h_right K₁)
  linarith

/-- **Triangle inequality for Le Cam deficiency** between Markov experiments. -/
theorem leCamDeficiency_triangle (P : Kernel Θ X) (Q : Kernel Θ Y) (R : Kernel Θ Z)
    [IsMarkovKernel P] [IsMarkovKernel Q] [IsMarkovKernel R] :
    leCamDeficiency P R ≤ leCamDeficiency P Q + leCamDeficiency Q R := by
  by_cases hPR : ∃ K : Kernel X Z, IsMarkovKernel K
  · by_cases hPQ : ∃ K₁ : Kernel X Y, IsMarkovKernel K₁
    · by_cases hQR : ∃ K₂ : Kernel Y Z, IsMarkovKernel K₂
      · exact leCamDeficiency_triangle_of_exists P Q R hPQ hQR
      · rw [leCamDeficiency_eq_one_of_not_exists Q R hQR]
        linarith [leCamDeficiency_le_one P R, leCamDeficiency_nonneg P Q]
    · rw [leCamDeficiency_eq_one_of_not_exists P Q hPQ]
      linarith [leCamDeficiency_le_one P R, leCamDeficiency_nonneg Q R]
  · rw [leCamDeficiency_eq_one_of_not_exists P R hPR]
    have hnot : ¬ (∃ K₁ : Kernel X Y, IsMarkovKernel K₁) ∨
        ¬ (∃ K₂ : Kernel Y Z, IsMarkovKernel K₂) := by
      by_contra hall
      push Not at hall
      obtain ⟨⟨K₁, _⟩, ⟨K₂, _⟩⟩ := hall
      exact hPR ⟨K₂ ∘ₖ K₁, inferInstance⟩
    rcases hnot with hPQ | hQR
    · rw [leCamDeficiency_eq_one_of_not_exists P Q hPQ]
      linarith [leCamDeficiency_nonneg Q R]
    · rw [leCamDeficiency_eq_one_of_not_exists Q R hQR]
      linarith [leCamDeficiency_nonneg P Q]

/-- **Triangle inequality for symmetric Le Cam distance** between Markov experiments. -/
theorem leCamDistance_triangle (P : Kernel Θ X) (Q : Kernel Θ Y) (R : Kernel Θ Z)
    [IsMarkovKernel P] [IsMarkovKernel Q] [IsMarkovKernel R] :
    leCamDistance P R ≤ leCamDistance P Q + leCamDistance Q R := by
  rw [leCamDistance_def, leCamDistance_def, leCamDistance_def]
  refine max_le ?_ ?_
  · exact (leCamDeficiency_triangle P Q R).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · refine (leCamDeficiency_triangle R Q P).trans ?_
    rw [add_comm (leCamDeficiency R Q) (leCamDeficiency Q P)]
    exact add_le_add (le_max_right (leCamDeficiency P Q) (leCamDeficiency Q P))
      (le_max_right (leCamDeficiency Q R) (leCamDeficiency R Q))

/-- **Data processing (post-garbling contraction)** on the target experiment for Le Cam
deficiency: post-composing `Q` with a Markov kernel `M` cannot increase `leCamDeficiency P ·`. -/
theorem leCamDeficiency_comp_right_le (P : Kernel Θ X) (Q : Kernel Θ Y)
    (M : Kernel Y Z) [IsMarkovKernel P] [IsMarkovKernel Q] [IsMarkovKernel M] :
    leCamDeficiency P (M ∘ₖ Q) ≤ leCamDeficiency P Q := by
  calc leCamDeficiency P (M ∘ₖ Q)
      ≤ leCamDeficiency P Q + leCamDeficiency Q (M ∘ₖ Q) := leCamDeficiency_triangle P Q (M ∘ₖ Q)
    _ = leCamDeficiency P Q := by
        rw [leCamDeficiency_eq_zero_of_isBlackwellSufficient
          (isBlackwellSufficient_comp_left Q M), add_zero]

/-- **Data processing on the source experiment** for Le Cam deficiency: garbling `P` by a Markov
kernel `M` can only increase the deficiency to `Q`. -/
theorem leCamDeficiency_le_comp_left (P : Kernel Θ X) (Q : Kernel Θ Z)
    (M : Kernel X Y) [IsMarkovKernel P] [IsMarkovKernel Q] [IsMarkovKernel M] :
    leCamDeficiency P Q ≤ leCamDeficiency (M ∘ₖ P) Q := by
  calc leCamDeficiency P Q
      ≤ leCamDeficiency P (M ∘ₖ P) + leCamDeficiency (M ∘ₖ P) Q :=
        leCamDeficiency_triangle P (M ∘ₖ P) Q
    _ = leCamDeficiency (M ∘ₖ P) Q := by
        rw [leCamDeficiency_eq_zero_of_isBlackwellSufficient
          (isBlackwellSufficient_comp_left P M), zero_add]

/-- Deterministic measurable pushforward contraction on the target experiment for Le Cam
deficiency. -/
theorem leCamDeficiency_map_right_le (P : Kernel Θ X) (Q : Kernel Θ Y)
    {f : Y → Z} (hf : Measurable f) [IsMarkovKernel P] [IsMarkovKernel Q] :
    leCamDeficiency P (Q.map f) ≤ leCamDeficiency P Q := by
  rw [← Kernel.deterministic_comp_eq_map hf]
  exact leCamDeficiency_comp_right_le P Q (Kernel.deterministic f hf)

/-- Deterministic measurable pushforward bound on the source experiment for Le Cam deficiency. -/
theorem leCamDeficiency_le_map_left (P : Kernel Θ X) (Q : Kernel Θ Z)
    {f : X → Y} (hf : Measurable f) [IsMarkovKernel P] [IsMarkovKernel Q] :
    leCamDeficiency P Q ≤ leCamDeficiency (P.map f) Q := by
  rw [← Kernel.deterministic_comp_eq_map hf]
  exact leCamDeficiency_le_comp_left P Q (Kernel.deterministic f hf)

/-- **Same-space total-variation bound for Le Cam deficiency**: when `P, Q : Kernel Θ X` share the
same observation space, `leCamDeficiency P Q ≤ ⨆ θ, probTvDist (P θ) (Q θ)`. -/
theorem leCamDeficiency_le_iSup_probTvDist (P Q : Kernel Θ X) :
    leCamDeficiency P Q ≤ ⨆ θ : Θ, probTvDist (P θ) (Q θ) := by
  refine (leCamDeficiency_le_of_isMarkovKernel P Q Kernel.id).trans_eq ?_
  simp [Kernel.id_comp]

/-- **Same-space total-variation bound for symmetric Le Cam distance**: when `P, Q : Kernel Θ X`
share the same observation space, `leCamDistance P Q ≤ ⨆ θ, probTvDist (P θ) (Q θ)`. -/
theorem leCamDistance_le_iSup_probTvDist (P Q : Kernel Θ X) :
    leCamDistance P Q ≤ ⨆ θ : Θ, probTvDist (P θ) (Q θ) := by
  rw [leCamDistance_def]
  exact max_le (leCamDeficiency_le_iSup_probTvDist P Q)
    ((leCamDeficiency_le_iSup_probTvDist Q P).trans_eq (by simp [probTvDist_comm]))

end LeCamDef

/-! ### Binary experiments and kernel-witnessed bounds -/

section BinaryExperiment

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Package a pair of measures `(P, Q)` on `X` as a binary statistical experiment
`Kernel Bool X`, mapping `false ↦ P` and `true ↦ Q`. -/
def binaryExperiment (P Q : Measure X) : Kernel Bool X where
  toFun b := if b then Q else P
  measurable' := measurable_of_countable _

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.binaryExperiment`. -/
theorem binaryExperiment_def (P Q : Measure X) :
    binaryExperiment P Q =
      { toFun := fun b ↦ if b then Q else P
        measurable' := measurable_of_countable _ } := by rfl

/-- Evaluating `binaryExperiment P Q` at hypothesis `false` returns `P`. -/
@[simp, grind =]
theorem binaryExperiment_false (P Q : Measure X) : binaryExperiment P Q false = P := by
  rw [binaryExperiment_def]
  rfl

/-- Evaluating `binaryExperiment P Q` at hypothesis `true` returns `Q`. -/
@[simp, grind =]
theorem binaryExperiment_true (P Q : Measure X) : binaryExperiment P Q true = Q := by
  rw [binaryExperiment_def]
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.binaryExperiment`. -/
theorem binaryExperiment_apply (P Q : Measure X) (b : Bool) :
    binaryExperiment P Q b = if b then Q else P := by
  cases b <;> simp

/-- When `P` and `Q` are probability measures, `binaryExperiment P Q` is a Markov kernel. -/
instance instIsMarkovKernelBinaryExperiment (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsMarkovKernel (binaryExperiment P Q) where
  isProbabilityMeasure b := by
    cases b
    · rw [binaryExperiment_false]; infer_instance
    · rw [binaryExperiment_true]; infer_instance

/-- Evaluating a Markov kernel composition `(K ∘ₖ binaryExperiment P Q)` at `false` gives
`K ∘ₘ P`. -/
@[simp]
theorem comp_binaryExperiment_false (K : Kernel X Y) (P Q : Measure X) :
    (K ∘ₖ binaryExperiment P Q) false = K ∘ₘ P := by
  rw [Kernel.comp_apply, binaryExperiment_false]

/-- Evaluating a Markov kernel composition `(K ∘ₖ binaryExperiment P Q)` at `true` gives
`K ∘ₘ Q`. -/
@[simp]
theorem comp_binaryExperiment_true (K : Kernel X Y) (P Q : Measure X) :
    (K ∘ₖ binaryExperiment P Q) true = K ∘ₘ Q := by
  rw [Kernel.comp_apply, binaryExperiment_true]

private lemma iSup_bool_eq_max (f : Bool → ℝ) : (⨆ b : Bool, f b) = max (f false) (f true) := by
  refine le_antisymm ?_ (max_le (le_ciSup (Set.finite_range f).bddAbove false)
    (le_ciSup (Set.finite_range f).bddAbove true))
  refine ciSup_le fun b ↦ ?_
  cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Any Markov kernel `K : Kernel X Y` yields
`leCamDeficiency (binaryExperiment P Q) (binaryExperiment P' Q') ≤
  max (probTvDist (K ∘ₘ P) P') (probTvDist (K ∘ₘ Q) Q')`. -/
theorem leCamDeficiency_binaryExperiment_le (P Q : Measure X) (P' Q' : Measure Y)
    (K : Kernel X Y) [IsMarkovKernel K] :
    leCamDeficiency (binaryExperiment P Q) (binaryExperiment P' Q') ≤
      max (probTvDist (K ∘ₘ P) P') (probTvDist (K ∘ₘ Q) Q') := by
  refine (leCamDeficiency_le_of_isMarkovKernel _ _ K).trans_eq ?_
  rw [iSup_bool_eq_max (fun b ↦ probTvDist ((K ∘ₖ binaryExperiment P Q) b)
    ((binaryExperiment P' Q') b))]
  simp

/-- **Le Cam distance bound on the same measurable space**: for binary experiments `(P, Q)` and
`(P', Q')` on `X`,
`leCamDistance (binaryExperiment P Q) (binaryExperiment P' Q') ≤
  max (probTvDist P P') (probTvDist Q Q')`. -/
theorem leCamDistance_binaryExperiment_le_max (P Q P' Q' : Measure X) :
    leCamDistance (binaryExperiment P Q) (binaryExperiment P' Q') ≤
      max (probTvDist P P') (probTvDist Q Q') := by
  refine (leCamDistance_le_iSup_probTvDist _ _).trans_eq ?_
  rw [iSup_bool_eq_max (fun b ↦ probTvDist ((binaryExperiment P Q) b)
    ((binaryExperiment P' Q') b))]
  simp

/-- **Two-sided kernel bound for binary Le Cam distance**: given Markov kernels `K : Kernel X Y`
and `L : Kernel Y X`, the symmetric Le Cam distance between `(P, Q)` and `(P', Q')` is bounded by
`max (max (probTvDist (K ∘ₘ P) P') (probTvDist (K ∘ₘ Q) Q'))
  (max (probTvDist (L ∘ₘ P') P) (probTvDist (L ∘ₘ Q') Q))`. -/
theorem leCamDistance_binaryExperiment_le_of_kernels (P Q : Measure X) (P' Q' : Measure Y)
    (K : Kernel X Y) [IsMarkovKernel K] (L : Kernel Y X) [IsMarkovKernel L] :
    leCamDistance (binaryExperiment P Q) (binaryExperiment P' Q') ≤
      max (max (probTvDist (K ∘ₘ P) P') (probTvDist (K ∘ₘ Q) Q'))
        (max (probTvDist (L ∘ₘ P') P) (probTvDist (L ∘ₘ Q') Q)) := by
  rw [leCamDistance_def]
  exact max_le (le_max_of_le_left (leCamDeficiency_binaryExperiment_le P Q P' Q' K))
    (le_max_of_le_right (leCamDeficiency_binaryExperiment_le P' Q' P Q L))

end BinaryExperiment

/-! ### Domain-authentic non-vacuity and separation witness on `Bool` -/

section Witness

private lemma probTvDist_bool_dirac_false (μ : Measure Bool) [IsProbabilityMeasure μ] :
    probTvDist μ (Measure.dirac false) = 1 - μ.real {false} := by
  rw [probTvDist_comm, probTvDist_dirac_left]

private lemma probTvDist_bool_dirac_true (μ : Measure Bool) [IsProbabilityMeasure μ] :
    probTvDist μ (Measure.dirac true) = 1 - μ.real {true} := by
  rw [probTvDist_comm, probTvDist_dirac_left]

private lemma sum_bool_measureReal (μ : Measure Bool) [IsProbabilityMeasure μ] :
    μ.real {false} + μ.real {true} = 1 := by
  have huniv : ({false} : Set Bool) ∪ {true} = Set.univ := by ext b; cases b <;> simp
  have hdisj : Disjoint ({false} : Set Bool) {true} := Set.disjoint_singleton.mpr (by decide)
  rw [← measureReal_union hdisj (measurableSet_singleton true), huniv, probReal_univ]

/-- **Exact separation witness on `Bool`**: comparing the noiseless identity experiment
`Kernel.id : Kernel Bool Bool` against the uninformative Dirac experiment
`Kernel.const Bool (Measure.dirac false)` yields
`leCamDistance (Kernel.id : Kernel Bool Bool) (Kernel.const Bool (Measure.dirac false)) = 1 / 2`,
strictly inside `(0, 1)`. -/
theorem leCamDistance_id_const_bool :
    leCamDistance (Kernel.id : Kernel Bool Bool)
      (Kernel.const Bool (Measure.dirac false)) = 1 / 2 := by
  let P0 : Kernel Bool Bool := Kernel.id
  let Q0 : Kernel Bool Bool := Kernel.const Bool (Measure.dirac false)
  have hPQ : leCamDeficiency P0 Q0 = 0 :=
    leCamDeficiency_eq_zero_of_isBlackwellSufficient (isBlackwellSufficient_id_const_bool)
  have hQP_le : leCamDeficiency Q0 P0 ≤ 1 / 2 := by
    let μh : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false +
      (1 / 2 : ℝ≥0∞) • Measure.dirac true
    have hμh : IsProbabilityMeasure μh := ⟨by
      simp only [μh, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.add_halves 1⟩
    let Kh : Kernel Bool Bool := Kernel.const Bool μh
    have hKh : IsMarkovKernel Kh := inferInstance
    refine leCamDeficiency_le_of_isMarkovKernel_forall Q0 P0 Kh (by norm_num) fun b ↦ ?_
    have hcomp : (Kh ∘ₖ Q0) b = μh := by simp [Kh, Q0]
    have hμ_false : μh.real {false} = 1 / 2 := by
      simp [μh, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton false)]
    have hμ_true : μh.real {true} = 1 / 2 := by
      simp [μh, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton true)]
    cases b
    · rw [hcomp, show P0 false = Measure.dirac false from rfl, probTvDist_bool_dirac_false,
        hμ_false]
      norm_num
    · rw [hcomp, show P0 true = Measure.dirac true from rfl, probTvDist_bool_dirac_true, hμ_true]
      norm_num
  have hQP_ge : 1 / 2 ≤ leCamDeficiency Q0 P0 := by
    have hK_ex : ∃ K : Kernel Bool Bool, IsMarkovKernel K :=
      ⟨(Kernel.id : Kernel Bool Bool), inferInstance⟩
    rw [leCamDeficiency_eq_sInf_of_exists Q0 P0 hK_ex]
    refine le_csInf (nonempty_markovKernel_range Q0 P0 hK_ex) ?_
    rintro _ ⟨⟨K, hK⟩, rfl⟩
    have : IsMarkovKernel K := hK
    let μ := K false
    have hμ : IsProbabilityMeasure μ := hK.isProbabilityMeasure false
    have hcomp : ∀ b : Bool, (K ∘ₖ Q0) b = μ := fun b ↦ by
      rw [Kernel.comp_apply]
      simpa [Q0, μ] using Measure.dirac_bind (Kernel.measurable K) false
    have hb : BddAbove (Set.range fun b : Bool ↦ probTvDist ((K ∘ₖ Q0) b) (P0 b)) :=
      bddAbove_probTvDist _ _
    have hf : probTvDist μ (Measure.dirac false) ≤
        ⨆ b : Bool, probTvDist ((K ∘ₖ Q0) b) (P0 b) := by
      simpa only [hcomp false, show P0 false = Measure.dirac false from rfl] using
        le_ciSup hb false
    have ht : probTvDist μ (Measure.dirac true) ≤
        ⨆ b : Bool, probTvDist ((K ∘ₖ Q0) b) (P0 b) := by
      simpa only [hcomp true, show P0 true = Measure.dirac true from rfl] using
        le_ciSup hb true
    rw [probTvDist_bool_dirac_false] at hf
    rw [probTvDist_bool_dirac_true] at ht
    linarith [sum_bool_measureReal μ]
  rw [leCamDistance_def, hPQ, le_antisymm hQP_le hQP_ge]
  norm_num

end Witness

end PaperLib.ProbabilityTheory
