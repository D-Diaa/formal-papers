/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Attractor.KellerSegelTuringLyapunov.TuringChemotaxisVirial
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Two-Species Turing Instability, Keller–Segel Free-Energy Scaling, and Discrete Log-HLS

This module establishes, using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Two-species activator–inhibitor Turing diffusion-driven instability criteria, critical squared
   wavenumber minimization, exact unstable wavenumber bands `(k₋, k₊)`, and activator–inhibitor
   sign constraints;
2. Continuous planar Keller–Segel free energy `PaperLib.Dynamics.Attractor.kellerSegelFreeEnergy`,
   exact dilation scaling around critical mass `8π`, scale invariance at `8π`, unboundedness below
   for `M > 8π`, and divergence to `+∞` under concentration for `0 < M < 8π`; and
3. Discrete Boltzmann entropy, regularized discrete Keller–Segel free energy, exact dilation
   scaling around critical mass `8π`, discrete Gibbs and uniform Jensen bounds, and discrete
   logarithmic Hardy–Littlewood–Sobolev coercivity with quadratic-moment tilting.

## Main definitions

* `PaperLib.Dynamics.Attractor.twoSpeciesDispersionMatrix`: linearized dispersion matrix
  `J - κ * diag(d₁, d₂)` at squared wavenumber `κ`.
* `PaperLib.Dynamics.Attractor.HasTuringDiffusionInstability`: predicate for diffusion-driven
  Turing instability of `(J; d₁, d₂)`.
* `PaperLib.Dynamics.Attractor.turingCriticalWavenumberSq`: critical squared wavenumber minimizing
  `det M(κ)`.
* `PaperLib.Dynamics.Attractor.turingBandLowerSq`,
  `PaperLib.Dynamics.Attractor.turingBandUpperSq`,
  `PaperLib.Dynamics.Attractor.turingBandLower`,
  `PaperLib.Dynamics.Attractor.turingBandUpper`: squared and linear unstable wavenumber band
  cutoffs.
* `PaperLib.Dynamics.Attractor.kellerSegelFreeEnergy`: continuous planar Keller–Segel free energy
  functional.
* `PaperLib.Dynamics.Attractor.discreteEntropy`: discrete Boltzmann entropy
  `∑ mᵢ log(mᵢ / (π rᵢ²))`.
* `PaperLib.Dynamics.Attractor.discreteKellerSegelFreeEnergy`: regularized discrete Keller–Segel
  free energy.

## Main results

* `PaperLib.Dynamics.Attractor.twoSpeciesDispersionMatrix_zero`,
  `PaperLib.Dynamics.Attractor.twoSpeciesDispersionMatrix_det_ge_critical`,
  `PaperLib.Dynamics.Attractor.turingInstability_twoSpecies_diffusionCriterion`,
  `PaperLib.Dynamics.Attractor.turingCriticalWavenumberSq_properties`,
  `PaperLib.Dynamics.Attractor.turingInstability_unstableBand_iff`: algebraic Turing
  instability criterion, critical wavenumber optimality, and exact unstable band `(k₋, k₊)`.
* `PaperLib.Dynamics.Attractor.HasTuringDiffusionInstability.diag_mul_neg`,
  `PaperLib.Dynamics.Attractor.HasTuringDiffusionInstability.offDiag_mul_neg`,
  `PaperLib.Dynamics.Attractor.HasTuringDiffusionInstability.diffusivity_ne`,
  `PaperLib.Dynamics.Attractor.HasTuringDiffusionInstability.diffusivity_lt_of_pos`,
  `PaperLib.Dynamics.Attractor.HasTuringDiffusionInstability.diffusivity_gt_of_pos`:
  activator–inhibitor sign laws and diffusivity asymmetry.
* `PaperLib.Dynamics.Attractor.kellerSegelFreeEnergy_zero`,
  `PaperLib.Dynamics.Attractor.chemotaxisMass_dilate`,
  `PaperLib.Dynamics.Attractor.kellerSegelFreeEnergy_dilate`,
  `PaperLib.Dynamics.Attractor.kellerSegelFreeEnergy_dilate_criticalMass`,
  `PaperLib.Dynamics.Attractor.tendsto_kellerSegelFreeEnergy_dilate_atBot_of_supercritical`,
  `PaperLib.Dynamics.Attractor.tendsto_kellerSegelFreeEnergy_dilate_atTop_of_subcritical`:
  continuous free-energy dilation scaling and critical `8π` trichotomy.
* `PaperLib.Dynamics.Attractor.discreteEntropy_zero`,
  `PaperLib.Dynamics.Attractor.discreteKellerSegelFreeEnergy_zero`,
  `PaperLib.Dynamics.Attractor.discreteKellerSegelFreeEnergy_dilate`,
  `PaperLib.Dynamics.Attractor.discreteGibbs_inequality`,
  `PaperLib.Dynamics.Attractor.discreteEntropy_jensen_lower_bound`,
  `PaperLib.Dynamics.Attractor.discreteKellerSegelFreeEnergy_subcritical_coercivity`,
  `PaperLib.Dynamics.Attractor.discreteEntropy_le_of_subcritical`,
  `PaperLib.Dynamics.Attractor.discreteEntropy_add_quadraticMoment_ge`,
  `PaperLib.Dynamics.Attractor.discreteKellerSegelFreeEnergy_add_quadraticMoment_ge`:
  discrete dilation law, Gibbs/Jensen entropy bounds, and discrete log-HLS coercivity.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Chapters 7
  and 8, ISBN 0-07-100276-6.
* [J. H. Hubbard and B. H. West, *Differential Equations: A Dynamical Systems
  Approach*][HubbardWest-ode] (1991), Texts in Applied Mathematics 5, Chapter 8 (Linear Systems in
  the Plane), doi:10.1007/978-1-4612-4192-8, ISBN 978-1-4612-8693-6.
* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004), Cambridge
  University Press, Chapters 3 and 5, ISBN 978-0-521-83378-3.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006), Wiley-Interscience,
  Hoboken, NJ, Chapter 2 (Theorem 2.7.1), doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* [M. E. Taylor, *Partial Differential Equations I. Basic Theory*][taylorPDE1] (2011), Applied
  Mathematical Sciences 115, Chapters 2, 3, and 5, doi:10.1007/978-1-4419-7055-8, ISBN
  978-1-4419-7054-1, MR2744150.

## Tags

Turing instability, pattern formation, Keller-Segel, critical mass, logarithmic
Hardy-Littlewood-Sobolev inequality, discrete entropy
-/

public section

noncomputable section

namespace PaperLib.Dynamics.Attractor

open _root_.Dynamics.KamkeFisherChemotaxis
  (chemotaxisMass chemotaxisMass_def kellerSegelCriticalMass kellerSegelCriticalMass_def)
open _root_.ODE
  (exists_pos_of_isPlanarCharRoot_of_det_neg forall_re_neg_of_charpoly_finTwo_iff
    isPlanarCharRoot_iff isPlanarCharRoot_iff_charpoly)
open Filter Matrix MeasureTheory Polynomial Real Set Topology

/-! ### 1. Two-Species Activator–Inhibitor Turing Diffusion-Driven Instability -/

/-- The linearized dispersion matrix `J - κ * diag(d₁, d₂)` at squared wavenumber `κ`. -/
def twoSpeciesDispersionMatrix (J : Matrix (Fin 2) (Fin 2) ℝ) (d₁ d₂ κ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  J - κ • Matrix.diagonal ![d₁, d₂]

/-- Definitional unfolding of `twoSpeciesDispersionMatrix`. -/
theorem twoSpeciesDispersionMatrix_def (J : Matrix (Fin 2) (Fin 2) ℝ) (d₁ d₂ κ : ℝ) :
    twoSpeciesDispersionMatrix J d₁ d₂ κ = J - κ • Matrix.diagonal ![d₁, d₂] := by
  rfl

/-- Entrywise evaluation of `twoSpeciesDispersionMatrix`. -/
@[simp]
theorem twoSpeciesDispersionMatrix_apply (J : Matrix (Fin 2) (Fin 2) ℝ) (d₁ d₂ κ : ℝ)
    (i j : Fin 2) :
    twoSpeciesDispersionMatrix J d₁ d₂ κ i j =
      J i j - (if i = j then κ * ![d₁, d₂] i else 0) := by
  rw [twoSpeciesDispersionMatrix_def]
  by_cases hij : i = j <;> simp [hij]

/-- At zero wavenumber `κ = 0`, the dispersion matrix reduces to the reaction Jacobian `J`. -/
@[simp]
theorem twoSpeciesDispersionMatrix_zero (J : Matrix (Fin 2) (Fin 2) ℝ) (d₁ d₂ : ℝ) :
    twoSpeciesDispersionMatrix J d₁ d₂ 0 = J := by
  rw [twoSpeciesDispersionMatrix_def, zero_smul, sub_zero]

/-- Diffusion-driven Turing instability for reaction matrix `J` and diffusivities `d₁, d₂`. -/
def HasTuringDiffusionInstability (J : Matrix (Fin 2) (Fin 2) ℝ) (d₁ d₂ : ℝ) : Prop :=
  0 < d₁ ∧ 0 < d₂ ∧
    (∀ μ : ℂ, (J.map Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0) ∧
    ∃ κ : ℝ, 0 < κ ∧ ∃ μ : ℂ,
      ((twoSpeciesDispersionMatrix J d₁ d₂ κ).map Complex.ofReal).charpoly.eval μ = 0 ∧ 0 < μ.re

/-- Definitional equality for `HasTuringDiffusionInstability`. -/
theorem hasTuringDiffusionInstability_def (J : Matrix (Fin 2) (Fin 2) ℝ) (d₁ d₂ : ℝ) :
    HasTuringDiffusionInstability J d₁ d₂ =
      (0 < d₁ ∧ 0 < d₂ ∧
        (∀ μ : ℂ, (J.map Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0) ∧
        ∃ κ : ℝ, 0 < κ ∧ ∃ μ : ℂ,
          ((twoSpeciesDispersionMatrix J d₁ d₂ κ).map Complex.ofReal).charpoly.eval μ = 0 ∧
          0 < μ.re) := by
  rfl

/-- Equivalence characterization of `HasTuringDiffusionInstability`. -/
theorem hasTuringDiffusionInstability_iff {J : Matrix (Fin 2) (Fin 2) ℝ} {d₁ d₂ : ℝ} :
    HasTuringDiffusionInstability J d₁ d₂ ↔
      0 < d₁ ∧ 0 < d₂ ∧
        (∀ μ : ℂ, (J.map Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0) ∧
        ∃ κ : ℝ, 0 < κ ∧ ∃ μ : ℂ,
          ((twoSpeciesDispersionMatrix J d₁ d₂ κ).map Complex.ofReal).charpoly.eval μ = 0 ∧
          0 < μ.re := by
  rfl

private lemma exists_charpoly_re_pos_iff_det_neg {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace < 0) :
    (∃ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ∧ 0 < μ.re) ↔ M.det < 0 := by
  refine ⟨fun ⟨μ, hμ, hre⟩ ↦ ?_, fun hdet ↦ ?_⟩
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h0 | hpos
    · have hev := isPlanarCharRoot_iff.mp ((isPlanarCharRoot_iff_charpoly M μ).mp hμ)
      rw [← Matrix.trace_fin_two, ← Matrix.det_fin_two, ← h0, Complex.ofReal_zero,
        add_zero] at hev
      rcases mul_eq_zero.mp (by linear_combination hev : μ * (μ - (M.trace : ℂ)) = 0) with
        hμ0 | hs
      · rw [hμ0] at hre
        simp at hre
      · have h1 := congrArg Complex.re (sub_eq_zero.mp hs)
        simp only [Complex.ofReal_re] at h1
        linarith
    · exact absurd ((forall_re_neg_of_charpoly_finTwo_iff M).mpr ⟨htr, hpos⟩ μ hμ)
        (not_lt.mpr hre.le)
  · rw [Matrix.det_fin_two] at hdet
    obtain ⟨μ, hμ, hroot⟩ := exists_pos_of_isPlanarCharRoot_of_det_neg hdet
    exact ⟨(μ : ℂ), (isPlanarCharRoot_iff_charpoly M μ).mpr hroot, by simpa using hμ⟩

/-- Trace of the two-species dispersion matrix as a linear function of `κ`. -/
theorem twoSpeciesDispersionMatrix_trace (J : Matrix (Fin 2) (Fin 2) ℝ) (d₁ d₂ κ : ℝ) :
    (twoSpeciesDispersionMatrix J d₁ d₂ κ).trace = J.trace - κ * (d₁ + d₂) := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp only [twoSpeciesDispersionMatrix_apply, Fin.isValue, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Determinant of the two-species dispersion matrix as a quadratic polynomial in `κ`. -/
theorem twoSpeciesDispersionMatrix_det (J : Matrix (Fin 2) (Fin 2) ℝ) (d₁ d₂ κ : ℝ) :
    (twoSpeciesDispersionMatrix J d₁ d₂ κ).det =
      d₁ * d₂ * κ ^ 2 - (d₂ * J 0 0 + d₁ * J 1 1) * κ + J.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [twoSpeciesDispersionMatrix_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
  ring

/-- Critical squared wavenumber `(d₂ J₀₀ + d₁ J₁₁) / (2 d₁ d₂)` minimizing `det M(κ)`. -/
def turingCriticalWavenumberSq (J : Matrix (Fin 2) (Fin 2) ℝ) (d₁ d₂ : ℝ) : ℝ :=
  (d₂ * J 0 0 + d₁ * J 1 1) / (2 * d₁ * d₂)

/-- Definitional formula for `turingCriticalWavenumberSq`. -/
theorem turingCriticalWavenumberSq_def (J : Matrix (Fin 2) (Fin 2) ℝ) (d₁ d₂ : ℝ) :
    turingCriticalWavenumberSq J d₁ d₂ = (d₂ * J 0 0 + d₁ * J 1 1) / (2 * d₁ * d₂) := by
  rfl

/-- Lower squared unstable wavenumber cutoff `κ₋(J, d₁, d₂)` for Turing instability. -/
def turingBandLowerSq (J : Matrix (Fin 2) (Fin 2) ℝ) (d₁ d₂ : ℝ) : ℝ :=
  ((d₂ * J 0 0 + d₁ * J 1 1) -
    Real.sqrt ((d₂ * J 0 0 + d₁ * J 1 1) ^ 2 - 4 * d₁ * d₂ * J.det)) / (2 * d₁ * d₂)

/-- Definitional formula for `turingBandLowerSq`. -/
theorem turingBandLowerSq_def (J : Matrix (Fin 2) (Fin 2) ℝ) (d₁ d₂ : ℝ) :
    turingBandLowerSq J d₁ d₂ =
      ((d₂ * J 0 0 + d₁ * J 1 1) -
        Real.sqrt ((d₂ * J 0 0 + d₁ * J 1 1) ^ 2 - 4 * d₁ * d₂ * J.det)) / (2 * d₁ * d₂) := by
  rfl

/-- Upper squared unstable wavenumber cutoff `κ₊(J, d₁, d₂)` for Turing instability. -/
def turingBandUpperSq (J : Matrix (Fin 2) (Fin 2) ℝ) (d₁ d₂ : ℝ) : ℝ :=
  ((d₂ * J 0 0 + d₁ * J 1 1) +
    Real.sqrt ((d₂ * J 0 0 + d₁ * J 1 1) ^ 2 - 4 * d₁ * d₂ * J.det)) / (2 * d₁ * d₂)

/-- Definitional formula for `turingBandUpperSq`. -/
theorem turingBandUpperSq_def (J : Matrix (Fin 2) (Fin 2) ℝ) (d₁ d₂ : ℝ) :
    turingBandUpperSq J d₁ d₂ =
      ((d₂ * J 0 0 + d₁ * J 1 1) +
        Real.sqrt ((d₂ * J 0 0 + d₁ * J 1 1) ^ 2 - 4 * d₁ * d₂ * J.det)) / (2 * d₁ * d₂) := by
  rfl

/-- Lower unstable wavenumber cutoff `k₋(J, d₁, d₂) = √κ₋(J, d₁, d₂)`. -/
def turingBandLower (J : Matrix (Fin 2) (Fin 2) ℝ) (d₁ d₂ : ℝ) : ℝ :=
  Real.sqrt (turingBandLowerSq J d₁ d₂)

/-- Definitional formula for `turingBandLower`. -/
theorem turingBandLower_def (J : Matrix (Fin 2) (Fin 2) ℝ) (d₁ d₂ : ℝ) :
    turingBandLower J d₁ d₂ = Real.sqrt (turingBandLowerSq J d₁ d₂) := by
  rfl

/-- Upper unstable wavenumber cutoff `k₊(J, d₁, d₂) = √κ₊(J, d₁, d₂)`. -/
def turingBandUpper (J : Matrix (Fin 2) (Fin 2) ℝ) (d₁ d₂ : ℝ) : ℝ :=
  Real.sqrt (turingBandUpperSq J d₁ d₂)

/-- Definitional formula for `turingBandUpper`. -/
theorem turingBandUpper_def (J : Matrix (Fin 2) (Fin 2) ℝ) (d₁ d₂ : ℝ) :
    turingBandUpper J d₁ d₂ = Real.sqrt (turingBandUpperSq J d₁ d₂) := by
  rfl

private lemma twoSpeciesDispersionMatrix_det_critical_neg {J : Matrix (Fin 2) (Fin 2) ℝ}
    {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hsqrt : 2 * Real.sqrt (d₁ * d₂ * J.det) < d₂ * J 0 0 + d₁ * J 1 1) :
    0 < turingCriticalWavenumberSq J d₁ d₂ ∧
      (twoSpeciesDispersionMatrix J d₁ d₂ (turingCriticalWavenumberSq J d₁ d₂)).det < 0 ∧
      4 * d₁ * d₂ * J.det < (d₂ * J 0 0 + d₁ * J 1 1) ^ 2 := by
  have hlin : 0 < d₂ * J 0 0 + d₁ * J 1 1 := lt_of_le_of_lt (by positivity) hsqrt
  have hpow : (2 * Real.sqrt (d₁ * d₂ * J.det)) ^ 2 < (d₂ * J 0 0 + d₁ * J 1 1) ^ 2 := by
    have : 0 ≤ 2 * Real.sqrt (d₁ * d₂ * J.det) := by positivity
    nlinarith
  have hdisc : 4 * d₁ * d₂ * J.det < (d₂ * J 0 0 + d₁ * J 1 1) ^ 2 := by
    by_cases hJ : 0 ≤ d₁ * d₂ * J.det
    · rw [mul_pow, Real.sq_sqrt hJ] at hpow
      linarith
    · exact lt_of_lt_of_le (by linarith [not_le.mp hJ]) (sq_nonneg _)
  refine ⟨by rw [turingCriticalWavenumberSq_def]; positivity, ?_, hdisc⟩
  rw [show (twoSpeciesDispersionMatrix J d₁ d₂ (turingCriticalWavenumberSq J d₁ d₂)).det =
      (4 * d₁ * d₂ * J.det - (d₂ * J 0 0 + d₁ * J 1 1) ^ 2) / (4 * d₁ * d₂) by
    rw [twoSpeciesDispersionMatrix_det, turingCriticalWavenumberSq_def]
    field_simp [hd₁.ne', hd₂.ne']
    ring]
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Global minimization of `κ ↦ det M(κ)` at `turingCriticalWavenumberSq J d₁ d₂`. -/
theorem twoSpeciesDispersionMatrix_det_ge_critical {J : Matrix (Fin 2) (Fin 2) ℝ}
    {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (κ : ℝ) :
    (twoSpeciesDispersionMatrix J d₁ d₂ (turingCriticalWavenumberSq J d₁ d₂)).det ≤
      (twoSpeciesDispersionMatrix J d₁ d₂ κ).det := by
  have hdiff :
      (twoSpeciesDispersionMatrix J d₁ d₂ κ).det -
        (twoSpeciesDispersionMatrix J d₁ d₂ (turingCriticalWavenumberSq J d₁ d₂)).det =
      d₁ * d₂ * (κ - turingCriticalWavenumberSq J d₁ d₂) ^ 2 := by
    rw [twoSpeciesDispersionMatrix_det, twoSpeciesDispersionMatrix_det,
      turingCriticalWavenumberSq_def]
    field_simp [hd₁.ne', hd₂.ne']
    ring
  linarith [mul_nonneg (mul_pos hd₁ hd₂).le
    (sq_nonneg (κ - turingCriticalWavenumberSq J d₁ d₂))]

/-- Necessary and sufficient algebraic conditions for two-species Turing instability. -/
theorem turingInstability_twoSpecies_diffusionCriterion
    {J : Matrix (Fin 2) (Fin 2) ℝ} {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    HasTuringDiffusionInstability J d₁ d₂ ↔
      J.trace < 0 ∧ 0 < J.det ∧ 2 * Real.sqrt (d₁ * d₂ * J.det) < d₂ * J 0 0 + d₁ * J 1 1 := by
  rw [hasTuringDiffusionInstability_iff, forall_re_neg_of_charpoly_finTwo_iff]
  refine ⟨fun ⟨_, _, ⟨htr, hdet⟩, κ, hκ, μ, hμ, hre⟩ ↦ ⟨htr, hdet, ?_⟩,
    fun ⟨htr, hdet, hsqrt⟩ ↦ ⟨hd₁, hd₂, ⟨htr, hdet⟩, ?_⟩⟩
  · -- Step 1: Extract `det M(κ) < 0` and minimize over `κ` at `turingCriticalWavenumberSq`.
    have hdet_κ := (exists_charpoly_re_pos_iff_det_neg
      (by rw [twoSpeciesDispersionMatrix_trace]; nlinarith)).mp ⟨μ, hμ, hre⟩
    have hlin : 0 < d₂ * J 0 0 + d₁ * J 1 1 := by
      rw [twoSpeciesDispersionMatrix_det] at hdet_κ
      exact pos_of_mul_pos_left
        (by nlinarith [mul_nonneg (mul_pos hd₁ hd₂).le (sq_nonneg κ)]) hκ.le
    have hcrit := (twoSpeciesDispersionMatrix_det_ge_critical hd₁ hd₂ κ).trans_lt hdet_κ
    rw [twoSpeciesDispersionMatrix_det, turingCriticalWavenumberSq_def] at hcrit
    have h4 : 4 * d₁ * d₂ * J.det < (d₂ * J 0 0 + d₁ * J 1 1) ^ 2 := by
      have hm := mul_lt_mul_of_pos_right hcrit (by positivity : 0 < 4 * d₁ * d₂)
      rw [zero_mul] at hm
      field_simp [hd₁.ne', hd₂.ne'] at hm
      linarith
    have hsq : (2 * Real.sqrt (d₁ * d₂ * J.det)) ^ 2 < (d₂ * J 0 0 + d₁ * J 1 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    nlinarith [hlin]
  · -- Step 2: Construct an unstable root at `κ = turingCriticalWavenumberSq J d₁ d₂`.
    obtain ⟨hκ_pos, hdet_κ, _⟩ := twoSpeciesDispersionMatrix_det_critical_neg hd₁ hd₂ hsqrt
    obtain ⟨μ, hμ, hre⟩ := (exists_charpoly_re_pos_iff_det_neg
      (by rw [twoSpeciesDispersionMatrix_trace]; nlinarith)).mpr hdet_κ
    exact ⟨_, hκ_pos, μ, hμ, hre⟩

/-- Positivity of the critical squared wavenumber, negative determinant, and unstable root. -/
theorem turingCriticalWavenumberSq_properties {J : Matrix (Fin 2) (Fin 2) ℝ} {d₁ d₂ : ℝ}
    (hT : HasTuringDiffusionInstability J d₁ d₂) :
    0 < turingCriticalWavenumberSq J d₁ d₂ ∧
      (twoSpeciesDispersionMatrix J d₁ d₂ (turingCriticalWavenumberSq J d₁ d₂)).det < 0 ∧
      ∃ μ : ℂ, ((twoSpeciesDispersionMatrix J d₁ d₂
        (turingCriticalWavenumberSq J d₁ d₂)).map Complex.ofReal).charpoly.eval μ = 0 ∧
        0 < μ.re := by
  obtain ⟨_, _, hsqrt⟩ := (turingInstability_twoSpecies_diffusionCriterion hT.1 hT.2.1).mp hT
  obtain ⟨hcrit, hdet, _⟩ := twoSpeciesDispersionMatrix_det_critical_neg hT.1 hT.2.1 hsqrt
  obtain ⟨μ, hμ, hre⟩ := (exists_charpoly_re_pos_iff_det_neg
    (by rw [twoSpeciesDispersionMatrix_trace]; nlinarith [hT.1, hT.2.1])).mpr hdet
  exact ⟨hcrit, hdet, μ, hμ, hre⟩

private lemma turingBand_vieta {J : Matrix (Fin 2) (Fin 2) ℝ} {d₁ d₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hdet : 0 < J.det)
    (hsqrt : 2 * Real.sqrt (d₁ * d₂ * J.det) < d₂ * J 0 0 + d₁ * J 1 1) :
    0 < turingBandLowerSq J d₁ d₂ ∧
      turingBandLowerSq J d₁ d₂ < turingBandUpperSq J d₁ d₂ ∧
      ∀ κ : ℝ, (twoSpeciesDispersionMatrix J d₁ d₂ κ).det =
        d₁ * d₂ * (κ - turingBandLowerSq J d₁ d₂) * (κ - turingBandUpperSq J d₁ d₂) := by
  set b := d₂ * J 0 0 + d₁ * J 1 1
  obtain ⟨_, _, hdisc⟩ := twoSpeciesDispersionMatrix_det_critical_neg hd₁ hd₂ hsqrt
  have hlin : 0 < b := lt_of_le_of_lt (by positivity) hsqrt
  have hsub : 0 < b ^ 2 - 4 * d₁ * d₂ * J.det := sub_pos.mpr hdisc
  have hslt : Real.sqrt (b ^ 2 - 4 * d₁ * d₂ * J.det) < b :=
    (Real.sqrt_lt_sqrt hsub.le (by nlinarith [mul_pos hd₁ hd₂])).trans_eq
      ((Real.sqrt_sq_eq_abs _).trans (abs_of_pos hlin))
  have hk1_pos : 0 < turingBandLowerSq J d₁ d₂ := by
    rw [turingBandLowerSq_def]
    exact div_pos (sub_pos.mpr hslt) (by positivity)
  have hk12_lt : turingBandLowerSq J d₁ d₂ < turingBandUpperSq J d₁ d₂ := by
    rw [turingBandLowerSq_def, turingBandUpperSq_def]
    exact (div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * d₁ * d₂)).mpr
      (by linarith [Real.sqrt_pos.mpr hsub])
  have hsum : turingBandLowerSq J d₁ d₂ + turingBandUpperSq J d₁ d₂ = b / (d₁ * d₂) := by
    rw [turingBandLowerSq_def, turingBandUpperSq_def]
    field_simp [hd₁.ne', hd₂.ne']
    ring
  have hprod : turingBandLowerSq J d₁ d₂ * turingBandUpperSq J d₁ d₂ = J.det / (d₁ * d₂) := by
    rw [turingBandLowerSq_def, turingBandUpperSq_def, div_mul_div_comm]
    set s := Real.sqrt (b ^ 2 - 4 * d₁ * d₂ * J.det)
    rw [show (b - s) * (b + s) = 4 * d₁ * d₂ * J.det by
      linear_combination -(Real.sq_sqrt hsub.le)]
    field_simp [hd₁.ne', hd₂.ne']
    ring
  refine ⟨hk1_pos, hk12_lt, fun κ ↦ ?_⟩
  rw [show d₁ * d₂ * (κ - turingBandLowerSq J d₁ d₂) * (κ - turingBandUpperSq J d₁ d₂) =
      d₁ * d₂ * κ ^ 2 - d₁ * d₂ * (turingBandLowerSq J d₁ d₂ + turingBandUpperSq J d₁ d₂) * κ +
        d₁ * d₂ * (turingBandLowerSq J d₁ d₂ * turingBandUpperSq J d₁ d₂) by ring,
    hsum, hprod, twoSpeciesDispersionMatrix_det]
  field_simp [hd₁.ne', hd₂.ne']
  ring

/-- Exact characterization of the open unstable wavenumber band `(k₋, k₊)`. -/
theorem turingInstability_unstableBand_iff {J : Matrix (Fin 2) (Fin 2) ℝ} {d₁ d₂ : ℝ}
    (hT : HasTuringDiffusionInstability J d₁ d₂) :
    0 < turingBandLower J d₁ d₂ ∧ turingBandLower J d₁ d₂ < turingBandUpper J d₁ d₂ ∧
      (∀ k : ℝ, 0 ≤ k → ((∃ μ : ℂ,
          ((twoSpeciesDispersionMatrix J d₁ d₂ (k ^ 2)).map Complex.ofReal).charpoly.eval μ = 0 ∧
          0 < μ.re) ↔ k ∈ Set.Ioo (turingBandLower J d₁ d₂) (turingBandUpper J d₁ d₂))) := by
  have hd₁ := hT.1
  have hd₂ := hT.2.1
  obtain ⟨htr, hdet, hsqrt⟩ := (turingInstability_twoSpecies_diffusionCriterion hd₁ hd₂).mp hT
  -- Step 1: Obtain positivity, ordering, and Vieta factorization of `κ₋` and `κ₊`.
  obtain ⟨hk1_pos, hk12_lt, hfac⟩ := turingBand_vieta hd₁ hd₂ hdet hsqrt
  have hk1_lt : 0 < turingBandLower J d₁ d₂ := Real.sqrt_pos.mpr hk1_pos
  refine ⟨hk1_lt, Real.sqrt_lt_sqrt hk1_pos.le hk12_lt, fun k hk ↦ ?_⟩
  -- Step 2: Reduce eigenvalue instability at mode `k ^ 2` to `det M(k ^ 2) < 0`.
  rw [exists_charpoly_re_pos_iff_det_neg
    (by rw [twoSpeciesDispersionMatrix_trace]; nlinarith [sq_nonneg k])]
  have hκ : (twoSpeciesDispersionMatrix J d₁ d₂ (k ^ 2)).det < 0 ↔
      turingBandLowerSq J d₁ d₂ < k ^ 2 ∧ k ^ 2 < turingBandUpperSq J d₁ d₂ := by
    rw [hfac (k ^ 2)]
    refine ⟨fun hneg ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦
      mul_neg_of_pos_of_neg (mul_pos (mul_pos hd₁ hd₂) (sub_pos.mpr h1)) (sub_neg.mpr h2)⟩
    · by_contra hle
      push Not at hle
      nlinarith [mul_nonneg (mul_pos hd₁ hd₂).le (mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr hle) (sub_nonpos.mpr (hle.trans hk12_lt.le)))]
    · by_contra hge
      push Not at hge
      nlinarith [mul_nonneg (mul_pos hd₁ hd₂).le
        (mul_nonneg (sub_nonneg.mpr (hk12_lt.le.trans hge)) (sub_nonneg.mpr hge))]
  -- Step 3: Pass from squared wavenumbers to `k ∈ (k₋, k₊)`.
  rw [hκ, ← Real.sq_sqrt hk1_pos.le, ← Real.sq_sqrt (hk1_pos.trans hk12_lt).le,
    ← turingBandLower_def, ← turingBandUpper_def, mem_Ioo]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_pow_lt_pow_left₀ 2 hk h1,
      lt_of_pow_lt_pow_left₀ 2
        (by rw [turingBandUpper_def]; exact Real.sqrt_nonneg _) h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨pow_lt_pow_left₀ h1 hk1_lt.le two_ne_zero,
      pow_lt_pow_left₀ h2 hk two_ne_zero⟩⟩

/-- Opposite-sign diagonal entries (`J₀₀ J₁₁ < 0`) in any two-species Turing system. -/
theorem HasTuringDiffusionInstability.diag_mul_neg {J : Matrix (Fin 2) (Fin 2) ℝ} {d₁ d₂ : ℝ}
    (hT : HasTuringDiffusionInstability J d₁ d₂) : J 0 0 * J 1 1 < 0 := by
  obtain ⟨htr, _, hsqrt⟩ := (turingInstability_twoSpecies_diffusionCriterion hT.1 hT.2.1).mp hT
  rw [Matrix.trace_fin_two] at htr
  have hlin : 0 < d₂ * J 0 0 + d₁ * J 1 1 := lt_of_le_of_lt (by positivity) hsqrt
  rcases lt_trichotomy (J 0 0) 0 with h00 | h00 | h00
  · exact mul_neg_of_neg_of_pos h00 (by nlinarith [hT.1, hT.2.1])
  · simp [h00] at htr hlin
    nlinarith [hT.1]
  · exact mul_neg_of_pos_of_neg h00 (by linarith)

/-- Opposite-sign cross-couplings (`J₀₁ J₁₀ < 0`) in any two-species Turing system. -/
theorem HasTuringDiffusionInstability.offDiag_mul_neg {J : Matrix (Fin 2) (Fin 2) ℝ} {d₁ d₂ : ℝ}
    (hT : HasTuringDiffusionInstability J d₁ d₂) : J 0 1 * J 1 0 < 0 := by
  have hdet := ((turingInstability_twoSpecies_diffusionCriterion hT.1 hT.2.1).mp hT).2.1
  rw [Matrix.det_fin_two] at hdet
  linarith [hT.diag_mul_neg]

/-- Necessity of unequal diffusivities `d₁ ≠ d₂` for Turing instability. -/
theorem HasTuringDiffusionInstability.diffusivity_ne {J : Matrix (Fin 2) (Fin 2) ℝ} {d₁ d₂ : ℝ}
    (hT : HasTuringDiffusionInstability J d₁ d₂) : d₁ ≠ d₂ := by
  rintro rfl
  obtain ⟨htr, _, hsqrt⟩ := (turingInstability_twoSpecies_diffusionCriterion hT.1 hT.1).mp hT
  rw [Matrix.trace_fin_two] at htr
  have := lt_of_le_of_lt (by positivity) hsqrt
  nlinarith [hT.1]

/-- When species `0` is self-activating (`0 < J₀₀`), species `1` must diffuse faster (`d₁ < d₂`). -/
theorem HasTuringDiffusionInstability.diffusivity_lt_of_pos {J : Matrix (Fin 2) (Fin 2) ℝ}
    {d₁ d₂ : ℝ} (hT : HasTuringDiffusionInstability J d₁ d₂) (h00 : 0 < J 0 0) : d₁ < d₂ := by
  obtain ⟨htr, _, hsqrt⟩ := (turingInstability_twoSpecies_diffusionCriterion hT.1 hT.2.1).mp hT
  rw [Matrix.trace_fin_two] at htr
  have : 0 < d₂ * J 0 0 + d₁ * J 1 1 := lt_of_le_of_lt (by positivity) hsqrt
  linarith [pos_of_mul_pos_left (by nlinarith [hT.1, hT.2.1] : 0 < (d₂ - d₁) * J 0 0) h00.le]

/-- When species `1` is self-activating (`0 < J₁₁`), species `0` must diffuse faster (`d₂ < d₁`). -/
theorem HasTuringDiffusionInstability.diffusivity_gt_of_pos {J : Matrix (Fin 2) (Fin 2) ℝ}
    {d₁ d₂ : ℝ} (hT : HasTuringDiffusionInstability J d₁ d₂) (h11 : 0 < J 1 1) : d₂ < d₁ := by
  obtain ⟨htr, _, hsqrt⟩ := (turingInstability_twoSpecies_diffusionCriterion hT.1 hT.2.1).mp hT
  rw [Matrix.trace_fin_two] at htr
  have : 0 < d₂ * J 0 0 + d₁ * J 1 1 := lt_of_le_of_lt (by positivity) hsqrt
  linarith [pos_of_mul_pos_left (by nlinarith [hT.1, hT.2.1] : 0 < (d₁ - d₂) * J 1 1) h11.le]

example :
    let J := Matrix.of ![![(1 : ℝ), -2], ![1, -3 / 2]]
    HasTuringDiffusionInstability J 1 10 ∧
      (∃ μ : ℂ,
        ((twoSpeciesDispersionMatrix J 1 10 (1 / 4)).map Complex.ofReal).charpoly.eval μ = 0 ∧
        0 < μ.re) ∧
      (∀ d : ℝ, ¬ HasTuringDiffusionInstability J d d) ∧
      (∀ d₁ d₂ : ℝ, ¬ HasTuringDiffusionInstability (Matrix.of ![![1, -2], ![1, 1]]) d₁ d₂) ∧
      (∀ d₁ d₂ : ℝ, ¬ HasTuringDiffusionInstability (Matrix.of ![![1, 2], ![2, 1]]) d₁ d₂) := by
  intro J
  refine ⟨by
    rw [turingInstability_twoSpecies_diffusionCriterion zero_lt_one (by norm_num),
      Matrix.trace_fin_two, Matrix.det_fin_two]
    dsimp [J]
    refine ⟨by norm_num, by norm_num, ?_⟩
    have hsq : (2 * Real.sqrt (1 * 10 * (1 * (-3 / 2) - (-2) * 1))) ^ 2 <
        ((10 : ℝ) * 1 + 1 * (-3 / 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg (1 * 10 * (1 * (-3 / 2) - (-2 : ℝ) * 1))],
    (exists_charpoly_re_pos_iff_det_neg (by
      rw [twoSpeciesDispersionMatrix_trace, Matrix.trace_fin_two]
      dsimp [J]
      norm_num)).mpr
      (by rw [twoSpeciesDispersionMatrix_det, Matrix.det_fin_two]; dsimp [J]; norm_num),
    fun d hT ↦ hT.diffusivity_ne rfl, fun d₁ d₂ hT ↦ ?_, fun d₁ d₂ hT ↦ ?_⟩
  · have htr := ((turingInstability_twoSpecies_diffusionCriterion hT.1 hT.2.1).mp hT).1
    rw [Matrix.trace_fin_two] at htr
    norm_num at htr
  · have hdet := ((turingInstability_twoSpecies_diffusionCriterion hT.1 hT.2.1).mp hT).2.1
    rw [Matrix.det_fin_two] at hdet
    norm_num at hdet

/-! ### 2. Continuous Free-Energy Functional and Dilation Scaling Laws -/

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma ae_ne_prod_fin2 : ∀ᵐ p : E2 × E2 ∂(volume.prod volume), p.1 ≠ p.2 := by
  rw [ae_iff, show {p : E2 × E2 | ¬ p.1 ≠ p.2} = {p | p.1 = p.2} by ext p; simp,
    Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
  simp [measure_singleton]

/-- Planar Keller–Segel free energy functional. -/
def kellerSegelFreeEnergy (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (∫ x, ρ x * Real.log (ρ x)) + (4 * Real.pi)⁻¹ * ∫ x, ∫ y, ρ x * ρ y * Real.log ‖x - y‖

/-- Definitional formula for `kellerSegelFreeEnergy`. -/
theorem kellerSegelFreeEnergy_def (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    kellerSegelFreeEnergy ρ = (∫ x, ρ x * Real.log (ρ x)) +
      (4 * Real.pi)⁻¹ * ∫ x, ∫ y, ρ x * ρ y * Real.log ‖x - y‖ := by
  rfl

/-- The zero density has zero Keller–Segel free energy. -/
@[simp]
theorem kellerSegelFreeEnergy_zero :
    kellerSegelFreeEnergy (0 : EuclideanSpace ℝ (Fin 2) → ℝ) = 0 := by
  simp [kellerSegelFreeEnergy_def]

private lemma integral_dilate_fin2 (lam : ℝ) (hlam : 0 < lam) (f : E2 → ℝ) :
    ∫ x : E2, lam⁻¹ ^ 2 * f (lam⁻¹ • x) = ∫ y : E2, f y := by
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E2)) f lam⁻¹
      (hR := (inv_pos.mpr hlam).le),
    finrank_euclideanSpace_fin, smul_eq_mul, inv_pow, inv_inv]
  field_simp [hlam.ne']

/-- Mass invariance under `L¹`-preserving dilation `x ↦ lam⁻¹ ^ 2 * ρ (lam⁻¹ • x)`. -/
theorem chemotaxisMass_dilate {lam : ℝ} (hlam : 0 < lam) (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    chemotaxisMass (fun x ↦ lam⁻¹ ^ 2 * ρ (lam⁻¹ • x)) = chemotaxisMass ρ := by
  rw [chemotaxisMass_def, chemotaxisMass_def]
  exact integral_dilate_fin2 lam hlam ρ

private lemma kellerSegelEntropy_dilate {lam : ℝ} (hlam : 0 < lam) {ρ : E2 → ℝ}
    (hρ : Integrable ρ) (hlog : Integrable (fun x ↦ ρ x * Real.log (ρ x))) :
    (∫ x : E2, lam⁻¹ ^ 2 * ρ (lam⁻¹ • x) * Real.log (lam⁻¹ ^ 2 * ρ (lam⁻¹ • x))) =
      -2 * chemotaxisMass ρ * Real.log lam + ∫ y : E2, ρ y * Real.log (ρ y) := by
  rw [show (fun x : E2 ↦ lam⁻¹ ^ 2 * ρ (lam⁻¹ • x) * Real.log (lam⁻¹ ^ 2 * ρ (lam⁻¹ • x))) =
      fun x ↦ lam⁻¹ ^ 2 * (-2 * Real.log lam * ρ (lam⁻¹ • x) +
        ρ (lam⁻¹ • x) * Real.log (ρ (lam⁻¹ • x))) from funext fun x ↦ by
      by_cases hr : ρ (lam⁻¹ • x) = 0
      · simp [hr]
      · rw [Real.log_mul (by positivity) hr, Real.log_pow, Real.log_inv]
        ring,
    integral_dilate_fin2 lam hlam (fun y ↦ -2 * Real.log lam * ρ y + ρ y * Real.log (ρ y)),
    integral_add (hρ.const_mul _) hlog, integral_const_mul, chemotaxisMass_def]
  ring

private lemma kellerSegelInteraction_dilate {lam : ℝ} (hlam : 0 < lam) {ρ : E2 → ℝ}
    (hρ : Integrable ρ)
    (hpair : Integrable (fun p : E2 × E2 ↦ ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖)) :
    (∫ x : E2, ∫ y : E2, (lam⁻¹ ^ 2 * ρ (lam⁻¹ • x)) * (lam⁻¹ ^ 2 * ρ (lam⁻¹ • y)) *
        Real.log ‖x - y‖) =
      Real.log lam * (chemotaxisMass ρ) ^ 2 +
        ∫ u : E2, ∫ v : E2, ρ u * ρ v * Real.log ‖u - v‖ := by
  have hinner : ∀ x : E2,
      (∫ y : E2, (lam⁻¹ ^ 2 * ρ (lam⁻¹ • x)) * (lam⁻¹ ^ 2 * ρ (lam⁻¹ • y)) * Real.log ‖x - y‖) =
      lam⁻¹ ^ 2 * (ρ (lam⁻¹ • x) * ∫ v : E2, ρ v * Real.log (lam * ‖lam⁻¹ • x - v‖)) := fun x ↦ by
    have hfun :
        (fun y : E2 ↦
          (lam⁻¹ ^ 2 * ρ (lam⁻¹ • x)) * (lam⁻¹ ^ 2 * ρ (lam⁻¹ • y)) * Real.log ‖x - y‖) =
        fun y ↦ (lam⁻¹ ^ 2 * ρ (lam⁻¹ • x)) *
          (lam⁻¹ ^ 2 * (ρ (lam⁻¹ • y) * Real.log (lam * ‖lam⁻¹ • x - lam⁻¹ • y‖))) :=
      funext fun y ↦ by
        have hsub : x - y = lam • (lam⁻¹ • x - lam⁻¹ • y) := by
          simp_rw [smul_sub, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
        conv_lhs => rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
        ring
    rw [hfun, integral_const_mul,
      integral_dilate_fin2 lam hlam (fun v ↦ ρ v * Real.log (lam * ‖lam⁻¹ • x - v‖))]
    ring
  have houter :
      (∫ x : E2, ∫ y : E2,
        (lam⁻¹ ^ 2 * ρ (lam⁻¹ • x)) * (lam⁻¹ ^ 2 * ρ (lam⁻¹ • y)) * Real.log ‖x - y‖) =
      ∫ u : E2, ∫ v : E2, ρ u * ρ v * Real.log (lam * ‖u - v‖) := by
    simp_rw [hinner]
    rw [integral_dilate_fin2 lam hlam (fun u ↦ ρ u * ∫ v : E2, ρ v * Real.log (lam * ‖u - v‖))]
    congr 1
    ext u
    rw [← integral_const_mul]
    congr 1
    ext v
    ring
  have hpp : Integrable (fun p : E2 × E2 ↦ ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖)
      (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod E2 E2]
  have hmp : Integrable (fun p : E2 × E2 ↦ Real.log lam * (ρ p.1 * ρ p.2))
      (volume.prod volume) :=
    (hρ.mul_prod hρ).const_mul _
  have hae : (fun p : E2 × E2 ↦ ρ p.1 * ρ p.2 * Real.log (lam * ‖p.1 - p.2‖)) =ᵐ[volume.prod
      volume] fun p ↦ Real.log lam * (ρ p.1 * ρ p.2) + ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖ := by
    filter_upwards [ae_ne_prod_fin2] with p hp
    rw [Real.log_mul hlam.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp))]
    ring
  rw [houter, ← integral_prod _ ((hmp.add hpp).congr hae.symm), integral_congr_ae hae,
    integral_add hmp hpp, integral_const_mul,
    integral_prod_mul (μ := (volume : Measure E2)) (ν := (volume : Measure E2)) ρ ρ,
    integral_prod _ hpp, chemotaxisMass_def]
  ring

/-- Exact dilation scaling law for `kellerSegelFreeEnergy` around critical mass `8π`. -/
theorem kellerSegelFreeEnergy_dilate {lam : ℝ} (hlam : 0 < lam)
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : Integrable ρ)
    (hlog : Integrable (fun x ↦ ρ x * Real.log (ρ x)))
    (hpair : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖)) :
    kellerSegelFreeEnergy (fun x ↦ lam⁻¹ ^ 2 * ρ (lam⁻¹ • x)) = kellerSegelFreeEnergy ρ -
      2 * chemotaxisMass ρ * (1 - chemotaxisMass ρ / (8 * Real.pi)) * Real.log lam := by
  rw [kellerSegelFreeEnergy_def, kellerSegelFreeEnergy_def,
    kellerSegelEntropy_dilate hlam hρ hlog,
    kellerSegelInteraction_dilate hlam hρ hpair, chemotaxisMass_def]
  have hpi := Real.pi_ne_zero
  field_simp
  ring

/-- Scale invariance of `kellerSegelFreeEnergy` at critical mass `8π`. -/
theorem kellerSegelFreeEnergy_dilate_criticalMass {lam : ℝ} (hlam : 0 < lam)
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : Integrable ρ)
    (hlog : Integrable (fun x ↦ ρ x * Real.log (ρ x)))
    (hpair : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖)) (hM : chemotaxisMass ρ = kellerSegelCriticalMass) :
    kellerSegelFreeEnergy (fun x ↦ lam⁻¹ ^ 2 * ρ (lam⁻¹ • x)) = kellerSegelFreeEnergy ρ := by
  rw [kellerSegelFreeEnergy_dilate hlam hρ hlog hpair, hM, kellerSegelCriticalMass_def]
  have hpi := Real.pi_ne_zero
  field_simp
  ring

/-- Supercritical mass (`M > 8π`) forces `kellerSegelFreeEnergy` to tend to `-∞` under concentration
as `lam → 0⁺`. -/
theorem tendsto_kellerSegelFreeEnergy_dilate_atBot_of_supercritical
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : Integrable ρ)
    (hlog : Integrable (fun x ↦ ρ x * Real.log (ρ x)))
    (hpair : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖))
    (hM : kellerSegelCriticalMass < chemotaxisMass ρ) :
    Tendsto (fun lam : ℝ ↦ kellerSegelFreeEnergy (fun x ↦ lam⁻¹ ^ 2 * ρ (lam⁻¹ • x)))
      (𝓝[>] (0 : ℝ)) atBot := by
  rw [kellerSegelCriticalMass_def] at hM
  rw [tendsto_congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun lam hlam ↦ by
    rw [kellerSegelFreeEnergy_dilate hlam hρ hlog hpair]))]
  have hc : 0 < 2 * chemotaxisMass ρ * (chemotaxisMass ρ / (8 * Real.pi) - 1) :=
    mul_pos (mul_pos zero_lt_two (by linarith [Real.pi_pos]))
      (sub_pos.mpr ((one_lt_div (by positivity)).mpr hM))
  refine Filter.tendsto_atBot.mpr fun B ↦ ?_
  filter_upwards [(Filter.Tendsto.const_mul_atBot hc Real.tendsto_log_nhdsGT_zero).eventually
    (Filter.eventually_le_atBot (B - kellerSegelFreeEnergy ρ))] with lam hlam
  linarith

/-- Positive subcritical mass (`0 < M < 8π`) forces `kellerSegelFreeEnergy` to tend to `+∞` under
concentration as `lam → 0⁺`. -/
theorem tendsto_kellerSegelFreeEnergy_dilate_atTop_of_subcritical
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : Integrable ρ)
    (hlog : Integrable (fun x ↦ ρ x * Real.log (ρ x)))
    (hpair : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖))
    (hM_pos : 0 < chemotaxisMass ρ) (hM_lt : chemotaxisMass ρ < kellerSegelCriticalMass) :
    Tendsto (fun lam : ℝ ↦ kellerSegelFreeEnergy (fun x ↦ lam⁻¹ ^ 2 * ρ (lam⁻¹ • x)))
      (𝓝[>] (0 : ℝ)) atTop := by
  rw [kellerSegelCriticalMass_def] at hM_lt
  rw [tendsto_congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun lam hlam ↦ by
    rw [kellerSegelFreeEnergy_dilate hlam hρ hlog hpair]))]
  have hc : -(2 * chemotaxisMass ρ * (1 - chemotaxisMass ρ / (8 * Real.pi))) < 0 := by
    linarith [mul_pos (mul_pos zero_lt_two hM_pos)
      (sub_pos.mpr ((div_lt_one (by positivity)).mpr hM_lt))]
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  filter_upwards
    [(Filter.Tendsto.const_mul_atBot_of_neg hc Real.tendsto_log_nhdsGT_zero).eventually
      (Filter.eventually_ge_atTop (B - kellerSegelFreeEnergy ρ))] with lam hlam
  linarith

/-! ### 3. Discrete Logarithmic Hardy–Littlewood–Sobolev Coercivity -/

/-- Discrete Boltzmann entropy `∑ mᵢ log(mᵢ / (π rᵢ²))` for particle masses `m` and radii `r`. -/
def discreteEntropy {N : ℕ} (m r : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, m i * Real.log (m i / (Real.pi * r i ^ 2))

/-- Definitional formula for `discreteEntropy`. -/
theorem discreteEntropy_def {N : ℕ} (m r : Fin N → ℝ) :
    discreteEntropy m r = ∑ i : Fin N, m i * Real.log (m i / (Real.pi * r i ^ 2)) := by
  rfl

/-- Discrete Boltzmann entropy vanishes for identically zero particle masses. -/
@[simp]
theorem discreteEntropy_zero {N : ℕ} (r : Fin N → ℝ) :
    discreteEntropy (0 : Fin N → ℝ) r = 0 := by
  simp [discreteEntropy_def]

/-- Regularized discrete Keller–Segel free energy on planar centers `x`. -/
def discreteKellerSegelFreeEnergy {N : ℕ} (m r : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  discreteEntropy m r + (4 * Real.pi)⁻¹ *
    ∑ i : Fin N, ∑ j : Fin N, m i * m j * Real.log (max ‖x i - x j‖ (Real.sqrt (r i * r j)))

/-- Definitional formula for `discreteKellerSegelFreeEnergy`. -/
theorem discreteKellerSegelFreeEnergy_def {N : ℕ} (m r : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    discreteKellerSegelFreeEnergy m r x = discreteEntropy m r + (4 * Real.pi)⁻¹ *
      ∑ i : Fin N, ∑ j : Fin N, m i * m j * Real.log (max ‖x i - x j‖ (Real.sqrt (r i * r j))) := by
  rfl

/-- Regularized discrete Keller–Segel free energy vanishes for identically zero particle masses. -/
@[simp]
theorem discreteKellerSegelFreeEnergy_zero {N : ℕ} (r : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    discreteKellerSegelFreeEnergy (0 : Fin N → ℝ) r x = 0 := by
  simp [discreteKellerSegelFreeEnergy_def]

private lemma discreteEntropy_dilate {N : ℕ} {m r : Fin N → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hr : ∀ i, 0 < r i) :
    discreteEntropy m (fun i ↦ lam * r i) =
      -2 * (∑ i, m i) * Real.log lam + discreteEntropy m r := by
  have ht : ∀ i, m i * Real.log (m i / (Real.pi * (lam * r i) ^ 2)) =
      -2 * Real.log lam * m i + m i * Real.log (m i / (Real.pi * r i ^ 2)) := fun i ↦ by
    by_cases hm : m i = 0
    · simp [hm]
    · have hden := (mul_pos Real.pi_pos (sq_pos_of_pos (hr i))).ne'
      rw [show m i / (Real.pi * (lam * r i) ^ 2) = lam⁻¹ ^ 2 * (m i / (Real.pi * r i ^ 2)) by
          field_simp [Real.pi_ne_zero, hlam.ne', (hr i).ne'],
        Real.log_mul (by positivity) (div_ne_zero hm hden), Real.log_pow, Real.log_inv]
      ring
  simp_rw [discreteEntropy_def, ht, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma discreteInteraction_dilate {N : ℕ} {m r : Fin N → ℝ}
    {x : Fin N → EuclideanSpace ℝ (Fin 2)} {lam : ℝ} (hlam : 0 < lam) (hr : ∀ i, 0 < r i) :
    (∑ i, ∑ j, m i * m j *
        Real.log (max ‖lam • x i - lam • x j‖ (Real.sqrt ((lam * r i) * (lam * r j))))) =
      Real.log lam * (∑ i, m i) ^ 2 +
        ∑ i, ∑ j, m i * m j * Real.log (max ‖x i - x j‖ (Real.sqrt (r i * r j))) := by
  have ht : ∀ i j, m i * m j * Real.log (max ‖lam • x i - lam • x j‖
        (Real.sqrt ((lam * r i) * (lam * r j)))) = Real.log lam * (m i * m j) +
      m i * m j * Real.log (max ‖x i - x j‖ (Real.sqrt (r i * r j))) := fun i j ↦ by
    have hpos : 0 < max ‖x i - x j‖ (Real.sqrt (r i * r j)) :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr (mul_pos (hr i) (hr j))) (le_max_right ‖x i - x j‖ _)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hlam,
      show (lam * r i) * (lam * r j) = lam ^ 2 * (r i * r j) by ring,
      Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le, ← mul_max_of_nonneg _ _ hlam.le,
      Real.log_mul hlam.ne' hpos.ne']
    ring
  simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Exact dilation scaling law for `discreteKellerSegelFreeEnergy` around critical mass `8π`. -/
theorem discreteKellerSegelFreeEnergy_dilate {N : ℕ} {m r : Fin N → ℝ}
    {x : Fin N → EuclideanSpace ℝ (Fin 2)} {lam : ℝ} (hlam : 0 < lam) (hr : ∀ i, 0 < r i) :
    discreteKellerSegelFreeEnergy m (fun i ↦ lam * r i) (fun i ↦ lam • x i) =
      discreteKellerSegelFreeEnergy m r x -
        2 * (∑ i, m i) * (1 - (∑ i, m i) / (8 * Real.pi)) * Real.log lam := by
  rw [discreteKellerSegelFreeEnergy_def, discreteKellerSegelFreeEnergy_def,
    discreteEntropy_dilate hlam hr, discreteInteraction_dilate hlam hr]
  have hpi := Real.pi_ne_zero
  field_simp
  ring

/-- Discrete Gibbs inequality `M log M ≤ ∑ mᵢ log(mᵢ / gᵢ)` for probability weights `g`. -/
theorem discreteGibbs_inequality {N : ℕ} {m g : Fin N → ℝ}
    (hm : ∀ i, 0 ≤ m i) (hg : ∀ i, 0 < g i) (hsum : ∑ i, g i = 1) :
    (∑ i, m i) * Real.log (∑ i, m i) ≤ ∑ i, m i * Real.log (m i / g i) := by
  let M : ℝ := ∑ i : Fin N, m i
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ hm i) with hM0 | hMpos
  · -- Step 1: When `M = 0`, nonnegativity forces `m ≡ 0` so both sides vanish.
    have hm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hm i).mp hM0.symm
    change M * Real.log M ≤ _
    rw [show M = 0 from hM0.symm, zero_mul,
      Finset.sum_eq_zero fun i _ ↦ by simp [hm0 i (Finset.mem_univ i)]]
  · -- Step 2: Apply `log u ≤ u - 1` at `u = M gᵢ / mᵢ` termwise and sum over `i`.
    have hpt : ∀ i, m i * Real.log M - m i * Real.log (m i / g i) ≤ M * g i - m i := fun i ↦ by
      rcases eq_or_lt_of_le (hm i) with hi0 | hipos
      · rw [← hi0]
        simp only [zero_mul, sub_zero]
        exact mul_nonneg hMpos.le (hg i).le
      · have hmul := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (mul_pos hMpos (hg i)) hipos)) hipos.le
        have h1 : m i * Real.log (M * g i / m i) =
            m i * Real.log M - m i * Real.log (m i / g i) := by
          rw [show M * g i / m i = M * (m i / g i)⁻¹ by field_simp [hipos.ne', (hg i).ne'],
            Real.log_mul hMpos.ne' (inv_ne_zero (div_ne_zero hipos.ne' (hg i).ne')), Real.log_inv]
          ring
        have h2 : m i * (M * g i / m i - 1) = M * g i - m i := by field_simp [hipos.ne']
        linarith
    have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum] at hle
    change M * Real.log M ≤ _
    dsimp [M] at hle ⊢
    linarith

/-- Uniform Jensen lower bound `M log(M / N) ≤ ∑ mᵢ log mᵢ` for nonnegative masses. -/
theorem discreteEntropy_jensen_lower_bound {N : ℕ} (hN : 0 < N) {m : Fin N → ℝ}
    (hm : ∀ i, 0 ≤ m i) :
    (∑ i, m i) * Real.log ((∑ i, m i) / N) ≤ ∑ i, m i * Real.log (m i) := by
  let M : ℝ := ∑ i : Fin N, m i
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hgibbs := discreteGibbs_inequality hm (fun (_ : Fin N) ↦ inv_pos.mpr hNpos)
    (by simp [hNpos.ne'])
  have hlhs : ∑ i, m i * Real.log (m i / (N : ℝ)⁻¹) =
      (∑ i, m i * Real.log (m i)) + M * Real.log N := by
    have ht : ∀ i, m i * Real.log (m i / (N : ℝ)⁻¹) = m i * Real.log (m i) + Real.log N * m i :=
      fun i ↦ by
        by_cases hi : m i = 0
        · simp [hi]
        · rw [div_inv_eq_mul, Real.log_mul hi hNpos.ne']
          ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp [M]
    ring
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ hm i) with hM0 | hMpos
  · have hm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hm i).mp hM0.symm
    change M * Real.log (M / N) ≤ _
    rw [show M = 0 from hM0.symm, zero_div, zero_mul,
      Finset.sum_eq_zero fun i _ ↦ by simp [hm0 i (Finset.mem_univ i)]]
  · change M * Real.log (M / N) ≤ _
    rw [Real.log_div hMpos.ne' hNpos.ne']
    linarith

private lemma discreteInteraction_ge_weighted_log_radius {N : ℕ} {m r : Fin N → ℝ}
    {x : Fin N → EuclideanSpace ℝ (Fin 2)} (hm : ∀ i, 0 ≤ m i) (hr : ∀ i, 0 < r i) :
    (∑ i, m i) * ∑ i, m i * Real.log (r i) ≤
      ∑ i, ∑ j, m i * m j * Real.log (max ‖x i - x j‖ (Real.sqrt (r i * r j))) := by
  have hsplit : ∑ i, ∑ j, m i * m j * ((1 / 2 : ℝ) * (Real.log (r i) + Real.log (r j))) =
      (∑ i, m i) * ∑ i, m i * Real.log (r i) := by
    have h1 : ∀ i, ∑ j, m i * m j * ((1 / 2 : ℝ) * (Real.log (r i) + Real.log (r j))) =
        (1 / 2 : ℝ) * ((m i * Real.log (r i)) * (∑ j, m j) +
          m i * ∑ j, m j * Real.log (r j)) := fun i ↦ by
      rw [show (fun j ↦ m i * m j * ((1 / 2 : ℝ) * (Real.log (r i) + Real.log (r j)))) =
          fun j ↦ (1 / 2 : ℝ) * ((m i * Real.log (r i)) * m j + m i * (m j * Real.log (r j)))
          from funext fun j ↦ by ring,
        ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  rw [← hsplit]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hm i) (hm j))
  have h1 := Real.log_le_log (Real.sqrt_pos.mpr (mul_pos (hr i) (hr j)))
    (le_max_right ‖x i - x j‖ (Real.sqrt (r i * r j)))
  rw [Real.log_sqrt (mul_pos (hr i) (hr j)).le, Real.log_mul (hr i).ne' (hr j).ne'] at h1
  linarith

private lemma discreteEntropy_add_two_mul_sum_log_radius {N : ℕ} {m r : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (hr : ∀ i, 0 < r i) :
    discreteEntropy m r + 2 * ∑ i, m i * Real.log (r i) =
      (∑ i, m i * Real.log (m i)) - (∑ i, m i) * Real.log Real.pi := by
  have ht : ∀ i, m i * Real.log (m i / (Real.pi * r i ^ 2)) + 2 * (m i * Real.log (r i)) =
      m i * Real.log (m i) - Real.log Real.pi * m i := fun i ↦ by
    rw [Real.log_div (hm i).ne' (mul_pos Real.pi_pos (sq_pos_of_pos (hr i))).ne',
      Real.log_mul Real.pi_ne_zero (pow_ne_zero 2 (hr i).ne'), Real.log_pow]
    ring
  simp_rw [discreteEntropy_def, Finset.mul_sum, ← Finset.sum_add_distrib, ht,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Discrete logarithmic Hardy–Littlewood–Sobolev free-energy coercivity estimate. -/
theorem discreteKellerSegelFreeEnergy_subcritical_coercivity {N : ℕ} (hN : 0 < N)
    {m r : Fin N → ℝ} {x : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hm : ∀ i, 0 < m i) (hr : ∀ i, 0 < r i) :
    (1 - (∑ i, m i) / (8 * Real.pi)) * discreteEntropy m r +
        ((∑ i, m i) / (8 * Real.pi)) *
          ((∑ i, m i) * Real.log ((∑ i, m i) / N) - (∑ i, m i) * Real.log Real.pi) ≤
      discreteKellerSegelFreeEnergy m r x := by
  let M : ℝ := ∑ i : Fin N, m i
  have hm_nn : ∀ i, 0 ≤ m i := fun i ↦ (hm i).le
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ hm_nn i
  -- Step 1: Bound the interaction energy below by `(4π)⁻¹ * M * ∑ mᵢ log rᵢ`.
  have hinter_ge := mul_le_mul_of_nonneg_left
    (discreteInteraction_ge_weighted_log_radius hm_nn hr (x := x))
    (by positivity : (0 : ℝ) ≤ (4 * Real.pi)⁻¹)
  -- Step 2: Split `H + (4π)⁻¹ M ∑ mᵢ log rᵢ` into convex combinations around `M / (8π)`.
  have hid : discreteEntropy m r + (4 * Real.pi)⁻¹ * (M * ∑ i, m i * Real.log (r i)) =
      (1 - M / (8 * Real.pi)) * discreteEntropy m r +
        (M / (8 * Real.pi)) * (discreteEntropy m r + 2 * ∑ i, m i * Real.log (r i)) := by
    have hpi := Real.pi_ne_zero
    field_simp
    ring
  -- Step 3: Apply Jensen's lower bound to `H + 2 ∑ mᵢ log rᵢ = ∑ mᵢ log mᵢ - M log π`.
  have hmul : (M / (8 * Real.pi)) * (M * Real.log (M / N) - M * Real.log Real.pi) ≤
      (M / (8 * Real.pi)) * (discreteEntropy m r + 2 * ∑ i, m i * Real.log (r i)) := by
    rw [discreteEntropy_add_two_mul_sum_log_radius hm hr]
    exact mul_le_mul_of_nonneg_left (by linarith [discreteEntropy_jensen_lower_bound hN hm_nn])
      (div_nonneg hM_nn (by positivity))
  rw [discreteKellerSegelFreeEnergy_def]
  change (1 - M / (8 * Real.pi)) * discreteEntropy m r +
    (M / (8 * Real.pi)) * (M * Real.log (M / N) - M * Real.log Real.pi) ≤ _
  linarith

/-- Subcritical upper bound on discrete Boltzmann entropy in terms of discrete free energy. -/
theorem discreteEntropy_le_of_subcritical {N : ℕ} (hN : 0 < N)
    {m r : Fin N → ℝ} {x : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hm : ∀ i, 0 < m i) (hr : ∀ i, 0 < r i) (hM : ∑ i, m i < 8 * Real.pi) :
    discreteEntropy m r ≤
      (1 - (∑ i, m i) / (8 * Real.pi))⁻¹ * (discreteKellerSegelFreeEnergy m r x -
        ((∑ i, m i) / (8 * Real.pi)) *
          ((∑ i, m i) * Real.log ((∑ i, m i) / N) - (∑ i, m i) * Real.log Real.pi)) := by
  have hcoerc := discreteKellerSegelFreeEnergy_subcritical_coercivity hN hm hr (x := x)
  rw [le_inv_mul_iff₀ (sub_pos.mpr ((div_lt_one (by positivity)).mpr hM))]
  linarith

/-- Gaussian-tilted lower bound for discrete Boltzmann entropy plus second spatial moment. -/
theorem discreteEntropy_add_quadraticMoment_ge {N : ℕ} (hN : 0 < N)
    {m r : Fin N → ℝ} {x : Fin N → EuclideanSpace ℝ (Fin 2)} {α : ℝ}
    (hm : ∀ i, 0 ≤ m i) (hr : ∀ i, 0 < r i) :
    (∑ i, m i) * Real.log ((∑ i, m i) / ∑ i, Real.pi * r i ^ 2 * Real.exp (-α * ‖x i‖ ^ 2)) ≤
      discreteEntropy m r + α * ∑ i, m i * ‖x i‖ ^ 2 := by
  let M : ℝ := ∑ i : Fin N, m i
  let Z : ℝ := ∑ i : Fin N, Real.pi * r i ^ 2 * Real.exp (-α * ‖x i‖ ^ 2)
  have htp : ∀ i, 0 < Real.pi * r i ^ 2 * Real.exp (-α * ‖x i‖ ^ 2) :=
    fun i ↦ mul_pos (mul_pos Real.pi_pos (sq_pos_of_pos (hr i))) (Real.exp_pos _)
  have hZ : 0 < Z := lt_of_lt_of_le (htp ⟨0, hN⟩)
    (Finset.single_le_sum (fun i _ ↦ (htp i).le) (Finset.mem_univ (⟨0, hN⟩ : Fin N)))
  let g : Fin N → ℝ := fun i ↦ (Real.pi * r i ^ 2 * Real.exp (-α * ‖x i‖ ^ 2)) / Z
  have hgibbs := discreteGibbs_inequality hm (fun i ↦ div_pos (htp i) hZ)
    (by rw [← Finset.sum_div, div_self hZ.ne'])
  have hlhs : ∑ i, m i * Real.log (m i / g i) =
      discreteEntropy m r + α * (∑ i, m i * ‖x i‖ ^ 2) + M * Real.log Z := by
    have ht : ∀ i, m i * Real.log (m i / g i) =
        m i * Real.log (m i / (Real.pi * r i ^ 2)) + α * (m i * ‖x i‖ ^ 2) + Real.log Z * m i :=
      fun i ↦ by
        by_cases hi : m i = 0
        · simp [hi]
        · have hden := (mul_pos Real.pi_pos (sq_pos_of_pos (hr i))).ne'
          have hrew : m i / g i = (m i / (Real.pi * r i ^ 2)) * (Z * Real.exp (α * ‖x i‖ ^ 2)) :=
            by
              dsimp [g]
              rw [show -α * ‖x i‖ ^ 2 = -(α * ‖x i‖ ^ 2) by ring, Real.exp_neg]
              field_simp [Real.pi_ne_zero, (hr i).ne', hZ.ne',
                (Real.exp_pos (α * ‖x i‖ ^ 2)).ne']
          rw [hrew, Real.log_mul (div_ne_zero hi hden) (mul_pos hZ (Real.exp_pos _)).ne',
            Real.log_mul hZ.ne' (Real.exp_pos _).ne', Real.log_exp]
          ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, discreteEntropy_def]
    dsimp [M]
    ring
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ hm i) with hM0 | hMpos
  · have hm0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hm i).mp hM0.symm
    change M * Real.log (M / Z) ≤ _
    rw [show M = 0 from hM0.symm, zero_div, zero_mul, discreteEntropy_def,
      Finset.sum_eq_zero fun i _ ↦ by simp [hm0 i (Finset.mem_univ i)],
      Finset.sum_eq_zero fun i _ ↦ by simp [hm0 i (Finset.mem_univ i)], mul_zero, add_zero]
  · change M * Real.log (M / Z) ≤ _
    dsimp [g, M] at hlhs
    rw [hlhs] at hgibbs
    rw [Real.log_div hMpos.ne' hZ.ne']
    dsimp [M]
    linarith

/-- Coercivity of subcritical regularized discrete free energy plus quadratic moment. -/
theorem discreteKellerSegelFreeEnergy_add_quadraticMoment_ge {N : ℕ} (hN : 0 < N)
    {m r : Fin N → ℝ} {x : Fin N → EuclideanSpace ℝ (Fin 2)} {α : ℝ}
    (hm : ∀ i, 0 < m i) (hr : ∀ i, 0 < r i) (hα : 0 < α) (hM : ∑ i, m i < 8 * Real.pi) :
    (1 - (∑ i, m i) / (8 * Real.pi)) *
        ((∑ i, m i) * Real.log ((∑ i, m i) / ∑ i, Real.pi * r i ^ 2 * Real.exp (-α * ‖x i‖ ^ 2))) +
        ((∑ i, m i) / (8 * Real.pi)) *
          ((∑ i, m i) * Real.log ((∑ i, m i) / N) - (∑ i, m i) * Real.log Real.pi) ≤
      discreteKellerSegelFreeEnergy m r x + α * ∑ i, m i * ‖x i‖ ^ 2 := by
  let M : ℝ := ∑ i : Fin N, m i
  have h1 : 0 < 1 - M / (8 * Real.pi) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hM)
  have hq : (1 - M / (8 * Real.pi)) * (α * ∑ i, m i * ‖x i‖ ^ 2) ≤ α * ∑ i, m i * ‖x i‖ ^ 2 :=
    mul_le_of_le_one_left
      (mul_nonneg hα.le (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hm i).le (sq_nonneg _)))
      (sub_le_self 1 (div_nonneg (Finset.sum_nonneg fun i _ ↦ (hm i).le) (by positivity)))
  have hcoerc := discreteKellerSegelFreeEnergy_subcritical_coercivity hN hm hr (x := x)
  have hmul := mul_le_mul_of_nonneg_left
    (discreteEntropy_add_quadraticMoment_ge hN (fun i ↦ (hm i).le) hr (x := x) (α := α)) h1.le
  linarith

example :
    let m₁ : Fin 2 → ℝ := ![1, 1]
    let r₁ : Fin 2 → ℝ := ![1, 1]
    let x₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, WithLp.toLp 2 ![1, 0]]
    (∑ i, m₁ i < 8 * Real.pi ∧
      (1 - (∑ i, m₁ i) / (8 * Real.pi)) * discreteEntropy m₁ r₁ +
          ((∑ i, m₁ i) / (8 * Real.pi)) *
            ((∑ i, m₁ i) * Real.log ((∑ i, m₁ i) / 2) - (∑ i, m₁ i) * Real.log Real.pi) ≤
        discreteKellerSegelFreeEnergy m₁ r₁ x₁) ∧
    let m₂ : Fin 1 → ℝ := ![16 * Real.pi]
    let r₂ : Fin 1 → ℝ := ![1]
    let x₂ : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![0]
    (8 * Real.pi < ∑ i, m₂ i ∧
      discreteKellerSegelFreeEnergy m₂ (fun i ↦ Real.exp (-1) * r₂ i)
          (fun i ↦ Real.exp (-1) • x₂ i) <
        discreteKellerSegelFreeEnergy m₂ r₂ x₂) := by
  dsimp only
  let m₁ : Fin 2 → ℝ := ![1, 1]
  let r₁ : Fin 2 → ℝ := ![1, 1]
  let x₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, WithLp.toLp 2 ![1, 0]]
  let m₂ : Fin 1 → ℝ := ![16 * Real.pi]
  let r₂ : Fin 1 → ℝ := ![1]
  let x₂ : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![0]
  have hdil₂ := discreteKellerSegelFreeEnergy_dilate (m := m₂) (r := r₂) (x := x₂)
    (Real.exp_pos (-1)) fun i ↦ by fin_cases i; norm_num [r₂]
  rw [Real.log_exp, show 2 * (∑ i, m₂ i) * (1 - (∑ i, m₂ i) / (8 * Real.pi)) * (-1) =
    32 * Real.pi by
      simp only [Fin.sum_univ_one, m₂, Matrix.cons_val_zero]
      have hpi := Real.pi_ne_zero
      field_simp
      ring] at hdil₂
  refine ⟨⟨(by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
               linarith [Real.two_le_pi]),
    discreteKellerSegelFreeEnergy_subcritical_coercivity (N := 2) zero_lt_two
      (m := m₁) (r := r₁) (x := x₁)
      (fun i ↦ by fin_cases i <;> norm_num [m₁]) (fun i ↦ by fin_cases i <;> norm_num [r₁])⟩,
    ⟨(by simp only [Fin.sum_univ_one, Matrix.cons_val_zero]; linarith [Real.pi_pos]),
     (by linarith [Real.pi_pos])⟩⟩

end PaperLib.Dynamics.Attractor

end
