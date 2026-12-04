/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Minimax.Spectral.LinearEstimation

/-!
# Saddle-Point Minimax Theory and Unconstrained Indicator Optimization

This module develops general minimax theory for linear spectral estimation over uncertainty sets
`D ⊆ (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ)`, all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Least favorable spectral densities and minimax-robust characteristics**:
   `ProbabilityTheory.IsLeastFavorableSpectralPair` and
   `ProbabilityTheory.IsMinimaxRobustCharacteristic`.
2. **Saddle-point equivalence and constrained maximization**:
   `ProbabilityTheory.IsSaddlePointSpectral`,
   `PaperLib.ProbabilityTheory.isSaddlePointSpectral_iff_constrainedMax`,
   `ProbabilityTheory.isLeastFavorable_and_isMinimaxRobust_of_saddlePoint`,
   `ProbabilityTheory.isLeastFavorable_and_isMinimaxRobust_of_constrainedMax`, and
   `ProbabilityTheory.isLeastFavorable_and_isMinimaxRobust_of_wiener_constrainedMax`.
3. **Unconstrained indicator-penalized optimization equivalence**:
   `ProbabilityTheory.unconstrainedSpectralObjective` (`Δ_D(F, G) = -Δ(h⁰; F, G) + δ((F, G) | D)`),
   `ProbabilityTheory.isMin_unconstrainedSpectralObjective_iff`,
   `ProbabilityTheory.isMin_unconstrainedSpectralObjective_iff_of_nonempty`,
   `PaperLib.ProbabilityTheory.isSaddlePointSpectral_iff_isMin_unconstrainedSpectralObjective`,
   and
   `ProbabilityTheory.isLeastFavorable_and_isMinimaxRobust_of_isMin_unconstrainedSpectralObjective`.

## Main definitions

* `ProbabilityTheory.IsLeastFavorableSpectralPair`: least favorable spectral density pair
  `(F₀, G₀) ∈ D` maximizing the optimal spectral MSE over `D`.
* `ProbabilityTheory.IsMinimaxRobustCharacteristic`: minimax-robust admissible spectral
  characteristic `h₀ ∈ H_D` minimizing the worst-case MSE `sSup` over `D`.
* `ProbabilityTheory.IsSaddlePointSpectral`: saddle point `(h₀, (F₀, G₀))` of
  `spectralEstimationMSE A` on `H_D × D`.
* `ProbabilityTheory.unconstrainedSpectralObjective`: extended-real indicator-penalized objective
  `-Δ(A; h₀; F, G) + δ((F, G) | D)`.

## Main results

* `PaperLib.ProbabilityTheory.isSaddlePointSpectral_iff_constrainedMax`: equivalence between
  saddle points on `H_D × D` and constrained maximization over `D` for optimal `h⁰ ∈ H_D`.
* `ProbabilityTheory.isLeastFavorable_and_isMinimaxRobust_of_saddlePoint`: saddle-point
  sufficiency for least-favorable pairs and minimax-robust characteristics.
* `ProbabilityTheory.isLeastFavorable_and_isMinimaxRobust_of_constrainedMax`: constrained
  maximization sufficiency for optimal characteristics in `commonAdmissibleSubspace K D`.
* `ProbabilityTheory.isMin_unconstrainedSpectralObjective_iff`,
  `ProbabilityTheory.isMin_unconstrainedSpectralObjective_iff_of_nonempty`: equivalence between
  finite global minimization of `unconstrainedSpectralObjective` and constrained maximization over
  `D`.
* `PaperLib.ProbabilityTheory.isSaddlePointSpectral_iff_isMin_unconstrainedSpectralObjective`:
  equivalence between saddle points on `H_D × D` and finite global minimization of
  `unconstrainedSpectralObjective`.
* `ProbabilityTheory.isLeastFavorable_and_isMinimaxRobust_of_isMin_unconstrainedSpectralObjective`,
  `ProbabilityTheory.isLeastFavorable_and_isMinimaxRobust_of_wiener_constrainedMax`:
  minimax-robust optimality from unconstrained indicator minimization and Wiener optimality.

## References

* A. M. Yaglom, *Correlation Theory of Stationary and Related Random Functions*, Springer, 1987,
  `doi:10.1007/978-1-4612-4628-2`.
* S. A. Kassam and H. V. Poor, *Robust techniques for signal processing: A survey*,
  Proceedings of the IEEE (1985), `doi:10.1109/proc.1985.13167`.
* J. Franke, *Minimax-robust prediction of discrete time series*, Zeitschrift für
  Wahrscheinlichkeitstheorie und Verwandte Gebiete (1985), `doi:10.1007/bf00532645`.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  `doi:10.1515/9781400873173`.

## Tags

minimax estimation, saddle point, least favorable spectral density, Wiener filter,
indicator objective
-/

public section

open MeasureTheory

namespace ProbabilityTheory

section MinimaxTheory

variable {N : ℕ}

/-- Least favorable spectral densities `(F⁰, G⁰) ∈ D`: `(F⁰, G⁰) ∈ D`, `(F⁰, G⁰)` admits an
optimal spectral characteristic `h⁰`, and `Δ(A; h⁰; F⁰, G⁰)` maximizes `Δ(A; h(F, G); F, G)` over
all `(F, G) ∈ D`. -/
@[expose] def IsLeastFavorableSpectralPair (K : Set (ℝ × ℝ)) (A : ℝ × ℝ → (Fin N → ℂ))
    (D : Set ((ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ)))
    (F₀ G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (F₀, G₀) ∈ D ∧
    ∃ h₀ : ℝ × ℝ → (Fin N → ℂ), IsOptimalSpectralCharacteristic K A F₀ G₀ h₀ ∧
      ∀ F G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ, (F, G) ∈ D →
        ∀ h : ℝ × ℝ → (Fin N → ℂ), IsOptimalSpectralCharacteristic K A F G h →
          spectralEstimationMSE A h F G ≤ spectralEstimationMSE A h₀ F₀ G₀

/-- Definitional unfolding of `ProbabilityTheory.IsLeastFavorableSpectralPair`. -/
lemma isLeastFavorableSpectralPair_def (K : Set (ℝ × ℝ)) (A : ℝ × ℝ → (Fin N → ℂ))
    (D : Set ((ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ)))
    (F₀ G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) :
    IsLeastFavorableSpectralPair K A D F₀ G₀ ↔
      (F₀, G₀) ∈ D ∧
        ∃ h₀ : ℝ × ℝ → (Fin N → ℂ), IsOptimalSpectralCharacteristic K A F₀ G₀ h₀ ∧
          ∀ F G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ, (F, G) ∈ D →
            ∀ h : ℝ × ℝ → (Fin N → ℂ), IsOptimalSpectralCharacteristic K A F G h →
              spectralEstimationMSE A h F G ≤ spectralEstimationMSE A h₀ F₀ G₀ :=
  Iff.rfl

/-- Minimax-robust spectral characteristic `h⁰ ∈ H_D`: `h⁰` belongs to
`commonAdmissibleSubspace K D` and minimizes `sup_{(F, G) ∈ D} Δ(A; h; F, G)` over `H_D`. -/
@[expose] def IsMinimaxRobustCharacteristic (K : Set (ℝ × ℝ)) (A : ℝ × ℝ → (Fin N → ℂ))
    (D : Set ((ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ)))
    (h₀ : ℝ × ℝ → (Fin N → ℂ)) : Prop :=
  h₀ ∈ commonAdmissibleSubspace K D ∧
    BddAbove ((fun p : (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) ×
        (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) ↦
      spectralEstimationMSE A h₀ p.1 p.2) '' D) ∧
    ∀ h ∈ commonAdmissibleSubspace K D,
      BddAbove ((fun p : (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) ×
          (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) ↦
        spectralEstimationMSE A h p.1 p.2) '' D) →
        sSup ((fun p : (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) ×
            (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) ↦
          spectralEstimationMSE A h₀ p.1 p.2) '' D) ≤
        sSup ((fun p : (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) ×
            (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) ↦
          spectralEstimationMSE A h p.1 p.2) '' D)

/-- Definitional unfolding of `ProbabilityTheory.IsMinimaxRobustCharacteristic`. -/
lemma isMinimaxRobustCharacteristic_def (K : Set (ℝ × ℝ)) (A : ℝ × ℝ → (Fin N → ℂ))
    (D : Set ((ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ)))
    (h₀ : ℝ × ℝ → (Fin N → ℂ)) :
    IsMinimaxRobustCharacteristic K A D h₀ ↔
      h₀ ∈ commonAdmissibleSubspace K D ∧
        BddAbove ((fun p : (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) ×
            (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) ↦
          spectralEstimationMSE A h₀ p.1 p.2) '' D) ∧
        ∀ h ∈ commonAdmissibleSubspace K D,
          BddAbove ((fun p : (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) ×
              (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) ↦
            spectralEstimationMSE A h p.1 p.2) '' D) →
            sSup ((fun p : (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) ×
                (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) ↦
              spectralEstimationMSE A h₀ p.1 p.2) '' D) ≤
            sSup ((fun p : (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) ×
                (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) ↦
              spectralEstimationMSE A h p.1 p.2) '' D) :=
  Iff.rfl

/-- Saddle-point property for `(h⁰, (F⁰, G⁰))` on `H_D × D`:
`Δ(A; h⁰; F, G) ≤ Δ(A; h⁰; F⁰, G⁰) ≤ Δ(A; h; F⁰, G⁰)` for all `h ∈ H_D` and `(F, G) ∈ D`. -/
@[expose] def IsSaddlePointSpectral (K : Set (ℝ × ℝ)) (A : ℝ × ℝ → (Fin N → ℂ))
    (D : Set ((ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ)))
    (h₀ : ℝ × ℝ → (Fin N → ℂ))
    (F₀ G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  h₀ ∈ commonAdmissibleSubspace K D ∧ (F₀, G₀) ∈ D ∧
    (∀ F G, (F, G) ∈ D → spectralEstimationMSE A h₀ F G ≤ spectralEstimationMSE A h₀ F₀ G₀) ∧
    (∀ h ∈ commonAdmissibleSubspace K D,
      spectralEstimationMSE A h₀ F₀ G₀ ≤ spectralEstimationMSE A h F₀ G₀)

/-- Definitional unfolding of `ProbabilityTheory.IsSaddlePointSpectral`. -/
lemma isSaddlePointSpectral_def (K : Set (ℝ × ℝ)) (A : ℝ × ℝ → (Fin N → ℂ))
    (D : Set ((ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ)))
    (h₀ : ℝ × ℝ → (Fin N → ℂ))
    (F₀ G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) :
    IsSaddlePointSpectral K A D h₀ F₀ G₀ ↔
      h₀ ∈ commonAdmissibleSubspace K D ∧ (F₀, G₀) ∈ D ∧
        (∀ F G, (F, G) ∈ D →
          spectralEstimationMSE A h₀ F G ≤ spectralEstimationMSE A h₀ F₀ G₀) ∧
        (∀ h ∈ commonAdmissibleSubspace K D,
          spectralEstimationMSE A h₀ F₀ G₀ ≤ spectralEstimationMSE A h F₀ G₀) :=
  Iff.rfl

end MinimaxTheory

end ProbabilityTheory

section

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

variable {N : ℕ}

/-- Saddle-point and constrained-maximization equivalence: when `h⁰ ∈ H_D` is optimal for
`(F⁰, G⁰)`, `(h⁰, (F⁰, G⁰))` is a saddle point on `H_D × D` iff `(F⁰, G⁰) ∈ D` solves the
constrained maximization problem `max_{(F, G) ∈ D} Δ(A; h⁰; F, G)`. -/
theorem isSaddlePointSpectral_iff_constrainedMax
    {K : Set (ℝ × ℝ)} {A : ℝ × ℝ → (Fin N → ℂ)}
    {D : Set ((ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ))}
    {h₀ : ℝ × ℝ → (Fin N → ℂ)}
    {F₀ G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hh₀_mem : h₀ ∈ commonAdmissibleSubspace K D)
    (hopt₀ : IsOptimalSpectralCharacteristic K A F₀ G₀ h₀) :
    IsSaddlePointSpectral K A D h₀ F₀ G₀ ↔
      ((F₀, G₀) ∈ D ∧ ∀ F G, (F, G) ∈ D →
        spectralEstimationMSE A h₀ F G ≤ spectralEstimationMSE A h₀ F₀ G₀) :=
  ⟨fun ⟨_, hFG₀_mem, hmax, _⟩ ↦ ⟨hFG₀_mem, hmax⟩,
   fun ⟨hFG₀_mem, hmax⟩ ↦ ⟨hh₀_mem, hFG₀_mem, hmax, fun h hh ↦
     hopt₀.2 h ((mem_commonAdmissibleSubspace_iff K D h).1 hh F₀ G₀ hFG₀_mem)⟩⟩

end PaperLib.ProbabilityTheory

end

namespace ProbabilityTheory

section MinimaxTheory

variable {N : ℕ}

/-- Saddle-point sufficiency: if `(h⁰, (F⁰, G⁰))` satisfies the saddle-point inequalities on
`H_D × D` and `h⁰` is optimal for `(F⁰, G⁰)`, then `(F⁰, G⁰)` is least favorable in `D` and
`h⁰` is minimax-robust in `D`. -/
theorem isLeastFavorable_and_isMinimaxRobust_of_saddlePoint
    {K : Set (ℝ × ℝ)} {A : ℝ × ℝ → (Fin N → ℂ)}
    {D : Set ((ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ))}
    {h₀ : ℝ × ℝ → (Fin N → ℂ)}
    {F₀ G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hsaddle : IsSaddlePointSpectral K A D h₀ F₀ G₀)
    (hopt₀ : IsOptimalSpectralCharacteristic K A F₀ G₀ h₀) :
    IsLeastFavorableSpectralPair K A D F₀ G₀ ∧ IsMinimaxRobustCharacteristic K A D h₀ := by
  rcases hsaddle with ⟨hh₀_mem, hFG₀_mem, hmax, hmin⟩
  refine ⟨⟨hFG₀_mem, h₀, hopt₀, fun F G hFG h hopt ↦ ?_⟩,
    ⟨hh₀_mem, ⟨spectralEstimationMSE A h₀ F₀ G₀, ?_⟩, fun h hh hbdd ↦ ?_⟩⟩
  · have hopt_le : spectralEstimationMSE A h F G ≤ spectralEstimationMSE A h₀ F G :=
      hopt.2 h₀ ((mem_commonAdmissibleSubspace_iff K D h₀).1 hh₀_mem F G hFG)
    exact hopt_le.trans (hmax F G hFG)
  · rintro _ ⟨⟨F, G⟩, hFG, rfl⟩
    exact hmax F G hFG
  · calc
      sSup ((fun p : (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) ×
          (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) ↦
        spectralEstimationMSE A h₀ p.1 p.2) '' D)
        ≤ spectralEstimationMSE A h₀ F₀ G₀ := by
            refine csSup_le ⟨_, ⟨(F₀, G₀), hFG₀_mem, rfl⟩⟩ ?_
            rintro _ ⟨⟨F, G⟩, hFG, rfl⟩
            exact hmax F G hFG
      _ ≤ spectralEstimationMSE A h F₀ G₀ := hmin h hh
      _ ≤ sSup ((fun p : (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) ×
            (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) ↦
          spectralEstimationMSE A h p.1 p.2) '' D) :=
          le_csSup hbdd ⟨(F₀, G₀), hFG₀_mem, rfl⟩

/-- Constrained-maximization characterization: if `h⁰` is optimal for `(F⁰, G⁰)`, belongs to
`commonAdmissibleSubspace K D`, and `(F⁰, G⁰) ∈ D` maximizes `Δ(A; h⁰; F, G)` over `(F, G) ∈ D`,
then `(F⁰, G⁰)` is least favorable in `D` and `h⁰` is minimax-robust in `D`. -/
theorem isLeastFavorable_and_isMinimaxRobust_of_constrainedMax
    {K : Set (ℝ × ℝ)} {A : ℝ × ℝ → (Fin N → ℂ)}
    {D : Set ((ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ))}
    {h₀ : ℝ × ℝ → (Fin N → ℂ)}
    {F₀ G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hFG₀_mem : (F₀, G₀) ∈ D)
    (hh₀_mem : h₀ ∈ commonAdmissibleSubspace K D)
    (hopt₀ : IsOptimalSpectralCharacteristic K A F₀ G₀ h₀)
    (hmax : ∀ F G, (F, G) ∈ D →
      spectralEstimationMSE A h₀ F G ≤ spectralEstimationMSE A h₀ F₀ G₀) :
    IsLeastFavorableSpectralPair K A D F₀ G₀ ∧ IsMinimaxRobustCharacteristic K A D h₀ :=
  isLeastFavorable_and_isMinimaxRobust_of_saddlePoint
    ((PaperLib.ProbabilityTheory.isSaddlePointSpectral_iff_constrainedMax hh₀_mem hopt₀).2
      ⟨hFG₀_mem, hmax⟩)
    hopt₀

/-- Unconstrained indicator-penalized convex objective
`Δ_D(F, G) = -Δ(A; h⁰; F, G) + δ((F, G) | D)` valued in `EReal`. -/
@[expose] noncomputable def unconstrainedSpectralObjective
    (A h₀ : ℝ × ℝ → (Fin N → ℂ))
    (D : Set ((ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ)))
    (p : (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ)) : EReal :=
  by
    classical
    exact if p ∈ D then ((-spectralEstimationMSE A h₀ p.1 p.2 : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `ProbabilityTheory.unconstrainedSpectralObjective`. -/
lemma unconstrainedSpectralObjective_def (A h₀ : ℝ × ℝ → (Fin N → ℂ))
    (D : Set ((ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ)))
    (p : (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ)) :
    unconstrainedSpectralObjective A h₀ D p =
      by
        classical
        exact if p ∈ D then ((-spectralEstimationMSE A h₀ p.1 p.2 : ℝ) : EReal) else ⊤ :=
  rfl

/-- Evaluation of `unconstrainedSpectralObjective` on `D`. -/
@[simp, grind =] lemma unconstrainedSpectralObjective_of_mem
    {A h₀ : ℝ × ℝ → (Fin N → ℂ)}
    {D : Set ((ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ))}
    {F G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} (hmem : (F, G) ∈ D) :
    unconstrainedSpectralObjective A h₀ D (F, G) =
      ((-spectralEstimationMSE A h₀ F G : ℝ) : EReal) := by
  simp [unconstrainedSpectralObjective_def, hmem]

/-- Evaluation of `unconstrainedSpectralObjective` off `D`. -/
@[simp, grind =] lemma unconstrainedSpectralObjective_of_notMem
    {A h₀ : ℝ × ℝ → (Fin N → ℂ)}
    {D : Set ((ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ))}
    {F G : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} (hmem : (F, G) ∉ D) :
    unconstrainedSpectralObjective A h₀ D (F, G) = ⊤ := by
  simp [unconstrainedSpectralObjective_def, hmem]

/-- Unconstrained indicator-penalized optimization equivalence: `(F⁰, G⁰)` attains a finite global
minimum of `unconstrainedSpectralObjective A h⁰ D` iff `(F⁰, G⁰) ∈ D` and `(F⁰, G⁰)` solves the
constrained maximization problem `max_{(F, G) ∈ D} Δ(A; h⁰; F, G)`. -/
theorem isMin_unconstrainedSpectralObjective_iff
    {A h₀ : ℝ × ℝ → (Fin N → ℂ)}
    {D : Set ((ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ))}
    {F₀ G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} :
    (unconstrainedSpectralObjective A h₀ D (F₀, G₀) < ⊤ ∧
      ∀ p, unconstrainedSpectralObjective A h₀ D (F₀, G₀) ≤
        unconstrainedSpectralObjective A h₀ D p) ↔
      ((F₀, G₀) ∈ D ∧ ∀ F G, (F, G) ∈ D →
        spectralEstimationMSE A h₀ F G ≤ spectralEstimationMSE A h₀ F₀ G₀) := by
  constructor
  · rintro ⟨hlt, hmin⟩
    have hmem : (F₀, G₀) ∈ D := by
      by_contra hnot
      rw [unconstrainedSpectralObjective_of_notMem hnot] at hlt
      exact lt_irrefl ⊤ hlt
    refine ⟨hmem, fun F G hFG ↦ ?_⟩
    have hle := hmin (F, G)
    rw [unconstrainedSpectralObjective_of_mem hmem, unconstrainedSpectralObjective_of_mem hFG,
      EReal.coe_le_coe_iff] at hle
    exact neg_le_neg_iff.mp hle
  · rintro ⟨hmem, hmax⟩
    rw [unconstrainedSpectralObjective_of_mem hmem]
    refine ⟨EReal.coe_lt_top _, fun ⟨F, G⟩ ↦ ?_⟩
    by_cases hFG : (F, G) ∈ D
    · rw [unconstrainedSpectralObjective_of_mem hFG, EReal.coe_le_coe_iff]
      exact neg_le_neg (hmax F G hFG)
    · rw [unconstrainedSpectralObjective_of_notMem hFG]
      exact le_top

/-- When `D` is nonempty, global minimization of `unconstrainedSpectralObjective A h⁰ D` is
equivalent to `(F⁰, G⁰) ∈ D` maximizing `Δ(A; h⁰; F, G)` over `D`. -/
theorem isMin_unconstrainedSpectralObjective_iff_of_nonempty
    {A h₀ : ℝ × ℝ → (Fin N → ℂ)}
    {D : Set ((ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ))}
    (hD : D.Nonempty) {F₀ G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ} :
    (∀ p, unconstrainedSpectralObjective A h₀ D (F₀, G₀) ≤
        unconstrainedSpectralObjective A h₀ D p) ↔
      ((F₀, G₀) ∈ D ∧ ∀ F G, (F, G) ∈ D →
        spectralEstimationMSE A h₀ F G ≤ spectralEstimationMSE A h₀ F₀ G₀) := by
  refine ⟨fun hmin ↦ isMin_unconstrainedSpectralObjective_iff.1 ⟨?_, hmin⟩,
    fun h ↦ (isMin_unconstrainedSpectralObjective_iff.2 h).2⟩
  rcases hD with ⟨⟨F₁, G₁⟩, hFG₁⟩
  have hle := hmin (F₁, G₁)
  rw [unconstrainedSpectralObjective_of_mem hFG₁] at hle
  exact lt_of_le_of_lt hle (EReal.coe_lt_top _)

end MinimaxTheory

end ProbabilityTheory

section

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

variable {N : ℕ}

/-- Saddle-point and unconstrained indicator-minimization equivalence: when `h⁰ ∈ H_D` is optimal
for `(F⁰, G⁰)`, `(h⁰, (F⁰, G⁰))` is a saddle point on `H_D × D` iff `(F⁰, G⁰)` attains a finite
global minimum of `unconstrainedSpectralObjective A h⁰ D`. -/
theorem isSaddlePointSpectral_iff_isMin_unconstrainedSpectralObjective
    {K : Set (ℝ × ℝ)} {A : ℝ × ℝ → (Fin N → ℂ)}
    {D : Set ((ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ))}
    {h₀ : ℝ × ℝ → (Fin N → ℂ)}
    {F₀ G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hh₀_mem : h₀ ∈ commonAdmissibleSubspace K D)
    (hopt₀ : IsOptimalSpectralCharacteristic K A F₀ G₀ h₀) :
    IsSaddlePointSpectral K A D h₀ F₀ G₀ ↔
      (unconstrainedSpectralObjective A h₀ D (F₀, G₀) < ⊤ ∧
        ∀ p, unconstrainedSpectralObjective A h₀ D (F₀, G₀) ≤
          unconstrainedSpectralObjective A h₀ D p) :=
  (isSaddlePointSpectral_iff_constrainedMax hh₀_mem hopt₀).trans
    isMin_unconstrainedSpectralObjective_iff.symm

end PaperLib.ProbabilityTheory

end

namespace ProbabilityTheory

section MinimaxTheory

variable {N : ℕ}

/-- Unconstrained indicator-penalized optimality implies that `(F⁰, G⁰)` is least favorable in `D`
and `h⁰` is minimax-robust in `D` whenever `h⁰` is optimal for `(F⁰, G⁰)` and lies in `H_D`. -/
theorem isLeastFavorable_and_isMinimaxRobust_of_isMin_unconstrainedSpectralObjective
    {K : Set (ℝ × ℝ)} {A : ℝ × ℝ → (Fin N → ℂ)}
    {D : Set ((ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ))}
    {h₀ : ℝ × ℝ → (Fin N → ℂ)}
    {F₀ G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hlt : unconstrainedSpectralObjective A h₀ D (F₀, G₀) < ⊤)
    (hmin : ∀ p, unconstrainedSpectralObjective A h₀ D (F₀, G₀) ≤
      unconstrainedSpectralObjective A h₀ D p)
    (hh₀_mem : h₀ ∈ commonAdmissibleSubspace K D)
    (hopt₀ : IsOptimalSpectralCharacteristic K A F₀ G₀ h₀) :
    IsLeastFavorableSpectralPair K A D F₀ G₀ ∧ IsMinimaxRobustCharacteristic K A D h₀ := by
  obtain ⟨hmem, hmax⟩ := isMin_unconstrainedSpectralObjective_iff.1 ⟨hlt, hmin⟩
  exact isLeastFavorable_and_isMinimaxRobust_of_constrainedMax hmem hh₀_mem hopt₀ hmax

/-- Wiener constrained-maximization characterization: under the dual `L²((F₀ + G₀)⁻¹)` minimality
condition and `h⁰ = wienerSpectralCharacteristic A (spatialFourierTransform2D K c) F₀ G₀ ∈ H_D`, if
`(F⁰, G⁰) ∈ D` solves the constrained maximization problem `max_{(F, G) ∈ D} Δ(A; h⁰; F, G)`,
then `(F⁰, G⁰)` is least favorable in `D` and `h⁰` is minimax-robust in `D`. -/
theorem isLeastFavorable_and_isMinimaxRobust_of_wiener_constrainedMax
    {K : Set (ℝ × ℝ)} (hK : IsClosed K)
    {A c : ℝ × ℝ → (Fin N → ℂ)}
    (hc : IntegrableOn c K volume)
    (hC : Integrable (spatialFourierTransform2D K c) volume)
    {D : Set ((ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) × (ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ))}
    {F₀ G₀ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hFG₀_mem : (F₀, G₀) ∈ D)
    (hF₀ : IsSpectralDensity2D F₀) (hG₀ : IsSpectralDensity2D G₀)
    (hPos : IsPosDefSpectralDensity2D (F₀ + G₀))
    (hMin : Integrable (fun p : ℝ × ℝ ↦
      (((F₀ + G₀) p)⁻¹).starQuadForm (spatialFourierTransform2D K c p) |>.re) volume)
    (hFin : HasFiniteSpectralMSE A (wienerSpectralCharacteristic A
      (spatialFourierTransform2D K c) F₀ G₀) F₀ G₀)
    (hh₀_mem : wienerSpectralCharacteristic A (spatialFourierTransform2D K c) F₀ G₀ ∈
      commonAdmissibleSubspace K D)
    (hmax : ∀ F G, (F, G) ∈ D →
      spectralEstimationMSE A (wienerSpectralCharacteristic A
        (spatialFourierTransform2D K c) F₀ G₀) F G ≤
      spectralEstimationMSE A (wienerSpectralCharacteristic A
        (spatialFourierTransform2D K c) F₀ G₀) F₀ G₀) :
    IsLeastFavorableSpectralPair K A D F₀ G₀ ∧
      IsMinimaxRobustCharacteristic K A D
        (wienerSpectralCharacteristic A (spatialFourierTransform2D K c) F₀ G₀) := by
  have hopt₀ := isOptimalSpectralCharacteristic_wiener hK hc hC hF₀ hG₀ hPos hMin hFin
    ((mem_commonAdmissibleSubspace_iff K D _).1 hh₀_mem F₀ G₀ hFG₀_mem)
  exact isLeastFavorable_and_isMinimaxRobust_of_constrainedMax hFG₀_mem hh₀_mem hopt₀ hmax

end MinimaxTheory

end ProbabilityTheory
