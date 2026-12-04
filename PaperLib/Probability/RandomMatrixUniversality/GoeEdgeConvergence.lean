/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.GoeEdgeConvergence.AiryStepFredholm
public import PaperLib.Probability.RandomMatrixUniversality.GoeEdgeConvergence.CauchyInterlacingParity
public import PaperLib.Probability.RandomMatrixUniversality.GoeEdgeConvergence.DyadicLagrange
public import PaperLib.Probability.RandomMatrixUniversality.GoeEdgeConvergence.EvenFredholmLimit
public import PaperLib.Probability.RandomMatrixUniversality.GoeEdgeConvergence.HermiteVolterraEdge

import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Soft-Edge Joint Airy Convergence and Anti-Concentration for the Real GOE

Pure-proof under standard Lean axioms of joint `k`-point soft-edge gap-probability convergence and
uniform boundary
anti-concentration for the real symmetric Gaussian Orthogonal Ensemble `gaussianEnsemble 1 (n + 1)`
under `gaussianMatrixMeasure (n + 1)` across all matrix dimensions `n : ℕ` (both even and odd):

* `GoeEdgeConvergence.CauchyInterlacingParity`: `goeEdgeGapProb`, principal-submatrix coupling,
  Cauchy eigenvalue interlacing, and abstract even-to-all-`N` parity transfer.
* `GoeEdgeConvergence.DyadicLagrange`: dyadic Lagrange interpolation polynomials on
  `{2 ^ (-ℓ) | ℓ ≤ M}`, uniform `2 ^ m₀` bound, Bernoulli tail bound, and Fredholm scaling and
  small-kernel perturbation estimates.
* `GoeEdgeConvergence.HermiteVolterraEdge`: Wallis/Stirling asymptotics for
  `hermiteGOECoeffEdge (2 * (m + 1)) → 1 / 2`, 1-step ladder bounds and limits for
  `rescaledHermiteFunc N (N - 2)`, uniform bounds and limits for `rescaledHermiteVolterra`, and
  row-exponential bounds for `rescaledHermiteSubKernel` and `airyEdgeKernel`.
* `GoeEdgeConvergence.AiryStepFredholm`: exact edge-rescaled finite-`N` GOE step-weight Fredholm
  determinant identity, uniform parameter-independent small-weight defect bounds, step-weight Airy
  convergence `tendsto_integral_goe_edge_stepWeight`, and shrinking-interval continuity.
* `GoeEdgeConvergence.EvenFredholmLimit`: even-size upper-edge tightness, even-size uniform
  boundary anti-concentration, and even-size joint `k`-point gap convergence.

## Main declarations

* `ProbabilityTheory.goeEdgeGapProb`: joint `k`-point upper-edge gap probability for the real
  symmetric Gaussian Orthogonal Ensemble `gaussianEnsemble 1 (n + 1)`.
* `ProbabilityTheory.exists_tendsto_goe_edgeGapProb`: convergence of `goeEdgeGapProb s n` as
  `n → ∞` across all `n : ℕ` for every `k ≥ 1` and `s : Fin k → ℝ`.
* `ProbabilityTheory.goe_edgeGapProb_anticonc`: uniform boundary anti-concentration
  `goeEdgeGapProb (s + 2 δ) n - goeEdgeGapProb (s - 2 δ) n ≤ ε` eventually as `n → ∞`.
* `ProbabilityTheory.exists_tendsto_edgeEigGapProb_goe`,
  `ProbabilityTheory.edgeEigGapProb_goe_anticonc`: corresponding `edgeEigGapProb` statements for
  direct use with `GoeEdgeGreenComparison.exists_tendsto_edgeEigGapProb_goe_of_goe_limit`.
* `ProbabilityTheory.goeEdgeGapProb_mem_Icc`, `ProbabilityTheory.goeEdgeGapProb_fin_one_zero_ge`,
  `ProbabilityTheory.goeEdgeGapProb_fin_one_neg_three_le`: bounds under standard Lean axioms and
  `1 × 1` Gaussian
  positive and `< 1` non-vacuity witnesses.

## Source correspondence

standard Lean axioms `β = 1` GOE soft-edge gap convergence and uniform boundary
anti-concentration for all `N`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology

namespace ProbabilityTheory

/-! ### All-`N` GOE soft-edge convergence and uniform boundary anti-concentration -/

/-- **Soft-edge joint Airy convergence for the real GOE**: for every `k ≥ 1` and threshold vector
`s : Fin k → ℝ`, the joint `k`-point upper-edge gap probability `goeEdgeGapProb s n` of
`gaussianEnsemble 1 (n + 1)` converges to a finite limit as `n → ∞` across all `n : ℕ`. -/
theorem exists_tendsto_goe_edgeGapProb {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℝ) :
    ∃ L : ℝ, Tendsto (goeEdgeGapProb s) atTop (𝓝 L) :=
  exists_tendsto_goe_edgeGapProb_of_even
    (fun {_k'} hk' t ↦ exists_tendsto_goe_edgeGapProb_even hk' t)
    (fun {_k'} hk' t {_ε} hε ↦ goe_edgeGapProb_anticonc_even hk' t hε)
    hk s

/-- **Uniform boundary anti-concentration for the real GOE soft edge**: for every `k ≥ 1`,
`s : Fin k → ℝ`, and `ε > 0`, there exists `δ > 0` such that eventually across all `n : ℕ`,
`goeEdgeGapProb (fun r ↦ s r + 2 * δ) n - goeEdgeGapProb (fun r ↦ s r - 2 * δ) n ≤ ε`. -/
theorem goe_edgeGapProb_anticonc {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop,
      goeEdgeGapProb (fun r ↦ s r + 2 * δ) n - goeEdgeGapProb (fun r ↦ s r - 2 * δ) n ≤ ε :=
  goe_edgeGapProb_anticonc_of_even
    (fun {_k'} hk' t ↦ exists_tendsto_goe_edgeGapProb_even hk' t)
    (fun {_k'} hk' t {_ε'} hε' ↦ goe_edgeGapProb_anticonc_even hk' t hε')
    hk s hε

/-- **Soft-edge joint convergence for `edgeEigGapProb` on GOE**: direct `edgeEigGapProb` form of
`exists_tendsto_goe_edgeGapProb` for `GoeEdgeGreenComparison`. -/
theorem exists_tendsto_edgeEigGapProb_goe {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℝ) :
    ∃ L : ℝ,
      Tendsto (edgeEigGapProb gaussianMatrixMeasure (gaussianEnsemble 1)
        (fun N _ ↦ isHermitian_gaussianEnsemble 1 N) s) atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := exists_tendsto_goe_edgeGapProb hk s
  refine ⟨L, hL.congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  exact goeEdgeGapProb_eq_edgeEigGapProb (hn.trans (Nat.le_succ n)) s

/-- **Uniform boundary anti-concentration for `edgeEigGapProb` on GOE**: direct `edgeEigGapProb`
form of `goe_edgeGapProb_anticonc` for `GoeEdgeGreenComparison`. -/
theorem edgeEigGapProb_goe_anticonc {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop,
      edgeEigGapProb gaussianMatrixMeasure (gaussianEnsemble 1)
          (fun N _ ↦ isHermitian_gaussianEnsemble 1 N) (fun r ↦ s r + 2 * δ) n -
        edgeEigGapProb gaussianMatrixMeasure (gaussianEnsemble 1)
          (fun N _ ↦ isHermitian_gaussianEnsemble 1 N) (fun r ↦ s r - 2 * δ) n ≤ ε := by
  obtain ⟨δ, hδ, hanti⟩ := goe_edgeGapProb_anticonc hk s hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hanti, Filter.eventually_ge_atTop k] with n hn hkn
  rw [← goeEdgeGapProb_eq_edgeEigGapProb (hkn.trans (Nat.le_succ n)),
    ← goeEdgeGapProb_eq_edgeEigGapProb (hkn.trans (Nat.le_succ n))]
  exact hn

/-! ### Under standard Lean axioms, bounds and `1 × 1` Gaussian non-vacuity witnesses -/

/-- Every `goeEdgeGapProb s n` lies in `[0, 1]`. -/
theorem goeEdgeGapProb_mem_Icc {k : ℕ} (s : Fin k → ℝ) (n : ℕ) :
    goeEdgeGapProb s n ∈ Set.Icc (0 : ℝ) 1 := by
  rw [goeEdgeGapProb_def]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

private lemma eigenvalues₀_gaussianEnsemble_one_fin_one (g : Fin 1 × Fin 1 → ℝ) :
    (isHermitian_gaussianEnsemble 1 1 g).eigenvalues₀ 0 = Real.sqrt 2 * g (0, 0) := by
  rw [_root_.Matrix.IsHermitian.eigenvalues₀_fin_one
      (isHermitian_gaussianEnsemble 1 1 g),
    gaussianEnsemble_apply_self_of_eq_one g rfl 0]
  simp [Real.sqrt_one, mul_comm]

private lemma map_neg_gaussianReal_zero_one :
    Measure.map (fun x : ℝ ↦ -x) (gaussianReal 0 1) = gaussianReal 0 1 := by
  simpa using (gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (-1)).map_eq

private lemma measureReal_gaussianMatrixMeasure_one_entry (S : Set ℝ) (hS : MeasurableSet S) :
    (gaussianMatrixMeasure 1).real {g : Fin 1 × Fin 1 → ℝ | g (0, 0) ∈ S} =
      (gaussianReal 0 1).real S := by
  have hlaw : HasLaw (fun g : Fin 1 × Fin 1 → ℝ ↦ g (0, 0))
      (gaussianReal 0 1) (gaussianMatrixMeasure 1) :=
    hasLaw_eval_gaussianMatrixMeasure 1 (0, 0)
  have hset : {g : Fin 1 × Fin 1 → ℝ | g (0, 0) ∈ S} =
      (fun g : Fin 1 × Fin 1 → ℝ ↦ g (0, 0)) ⁻¹' S := rfl
  rw [hset, Measure.real_def,
    ← Measure.map_apply (measurable_pi_apply ((0, 0) : Fin 1 × Fin 1)) hS,
    hlaw.map_eq, ← Measure.real_def]

/-- Concrete `1 × 1` Gaussian non-vacuity witness: `1 / 2 ≤ goeEdgeGapProb (fun _ : Fin 1 ↦ 0) 0`
(hence strictly positive). -/
theorem goeEdgeGapProb_fin_one_zero_ge :
    (1 / 2 : ℝ) ≤ goeEdgeGapProb (fun _ : Fin 1 ↦ (0 : ℝ)) 0 := by
  rw [goeEdgeGapProb_def]
  have hsub : {g : Fin 1 × Fin 1 → ℝ | g (0, 0) ≤ 0} ⊆
      {g : Fin 1 × Fin 1 → ℝ | ∀ r : Fin 1,
        (((0 : ℕ) + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
          ((if hr : r.val < 0 + 1 then
              (isHermitian_gaussianEnsemble 1 (0 + 1) g).eigenvalues₀
                ⟨r.val, by simp⟩
            else 0) - 2) ≤ 0} := by
    intro g hg r
    fin_cases r
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, one_mul, Nat.zero_lt_one, ↓reduceDIte]
    have hidx : (⟨0, by simp⟩ : Fin (Fintype.card (Fin 1))) = 0 := Fin.ext rfl
    rw [hidx, eigenvalues₀_gaussianEnsemble_one_fin_one g]
    have hnonpos : Real.sqrt 2 * g (0, 0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hg
    linarith
  have hle_eq : (gaussianReal 0 1).real (Set.Iic (0 : ℝ)) =
      (gaussianReal 0 1).real (Set.Ici (0 : ℝ)) := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by ext x; simp
    calc (gaussianReal 0 1).real (Set.Iic (0 : ℝ))
        = (Measure.map (fun x : ℝ ↦ -x) (gaussianReal 0 1)).real (Set.Iic (0 : ℝ)) := by
          rw [map_neg_gaussianReal_zero_one]
      _ = (gaussianReal 0 1).real ((fun x : ℝ ↦ -x) ⁻¹' Set.Iic (0 : ℝ)) := by
          rw [Measure.real_def, Measure.map_apply measurable_neg measurableSet_Iic,
            ← Measure.real_def]
      _ = (gaussianReal 0 1).real (Set.Ici (0 : ℝ)) := by rw [hpre]
  have hunion : (Set.Iic (0 : ℝ) ∪ Set.Ici (0 : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_univ, iff_true]
    exact le_total x 0
  have hhalf : (1 / 2 : ℝ) ≤ (gaussianReal 0 1).real (Set.Iic (0 : ℝ)) := by
    have hadd := measureReal_union_le (μ := gaussianReal 0 1) (Set.Iic (0 : ℝ)) (Set.Ici (0 : ℝ))
    rw [hunion, Measure.real_def, measure_univ, ENNReal.toReal_one, ← hle_eq] at hadd
    linarith
  have hmeas_g := measureReal_gaussianMatrixMeasure_one_entry (Set.Iic 0) measurableSet_Iic
  exact (hhalf.trans_eq hmeas_g.symm).trans (measureReal_mono hsub)

/-- Concrete `1 × 1` Gaussian non-vacuity upper bound:
`goeEdgeGapProb (fun _ : Fin 1 ↦ -3) 0 ≤ 1 / 2` (hence strictly less than `1`). -/
theorem goeEdgeGapProb_fin_one_neg_three_le :
    goeEdgeGapProb (fun _ : Fin 1 ↦ (-3 : ℝ)) 0 ≤ (1 / 2 : ℝ) := by
  rw [goeEdgeGapProb_def]
  have hsub : {g : Fin 1 × Fin 1 → ℝ | ∀ r : Fin 1,
        (((0 : ℕ) + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
          ((if hr : r.val < 0 + 1 then
              (isHermitian_gaussianEnsemble 1 (0 + 1) g).eigenvalues₀
                ⟨r.val, by simp⟩
            else 0) - 2) ≤ (-3 : ℝ)} ⊆
      {g : Fin 1 × Fin 1 → ℝ | g (0, 0) < 0} := by
    intro g hg
    have hg0 := hg 0
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, one_mul, Fin.val_zero, Nat.zero_lt_one,
      ↓reduceDIte] at hg0
    have hidx : (⟨0, by simp⟩ : Fin (Fintype.card (Fin 1))) = 0 := Fin.ext rfl
    rw [hidx, eigenvalues₀_gaussianEnsemble_one_fin_one g] at hg0
    by_contra hge
    have hge' : 0 ≤ g (0, 0) := not_lt.mp hge
    have hnn : 0 ≤ Real.sqrt 2 * g (0, 0) := mul_nonneg (Real.sqrt_nonneg _) hge'
    linarith
  have hlt_eq : (gaussianReal 0 1).real (Set.Iio (0 : ℝ)) =
      (gaussianReal 0 1).real (Set.Ioi (0 : ℝ)) := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by ext x; simp
    calc (gaussianReal 0 1).real (Set.Iio (0 : ℝ))
        = (Measure.map (fun x : ℝ ↦ -x) (gaussianReal 0 1)).real (Set.Iio (0 : ℝ)) := by
          rw [map_neg_gaussianReal_zero_one]
      _ = (gaussianReal 0 1).real ((fun x : ℝ ↦ -x) ⁻¹' Set.Iio (0 : ℝ)) := by
          rw [Measure.real_def, Measure.map_apply measurable_neg measurableSet_Iio,
            ← Measure.real_def]
      _ = (gaussianReal 0 1).real (Set.Ioi (0 : ℝ)) := by rw [hpre]
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2
  have hhalf : (gaussianReal 0 1).real (Set.Iio (0 : ℝ)) ≤ (1 / 2 : ℝ) := by
    have hadd : (gaussianReal 0 1).real (Set.Iio (0 : ℝ)) +
          (gaussianReal 0 1).real (Set.Ioi (0 : ℝ)) =
        (gaussianReal 0 1).real (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) :=
      (measureReal_union hdisj measurableSet_Ioi).symm
    have hle1 : (gaussianReal 0 1).real (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) ≤ 1 :=
      measureReal_le_one
    rw [← hlt_eq] at hadd
    linarith
  have hmeas_g := measureReal_gaussianMatrixMeasure_one_entry (Set.Iio 0) measurableSet_Iio
  exact (measureReal_mono hsub).trans (hmeas_g ▸ hhalf)

end ProbabilityTheory
