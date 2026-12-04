/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

import PaperLib.Analysis.Normed.Lp.WeakCompactness

/-!
# Weak Compactness and Mazur Approximation for Velocity-Gradient Fields

Specializes the general $L^2(\mu; \mathbb{R}^\iota)$ weak sequential compactness, weighted lower
semicontinuity, set-integral lower semicontinuity, and Mazur convex-combination approximation
theorems of `PaperLib.Analysis.Normed.Lp.WeakCompactness` to `VelGrad3`-valued spatial
velocity-gradient fields equipped with `velGradNormSq`, proved under standard Lean axioms.

## Main results

* `PaperLib.Analysis.IncompressibleNavierStokesRegularity.velGradNormSq_weighted_lsc`
* `PaperLib.Analysis.IncompressibleNavierStokesRegularity.velGradNormSq_setIntegral_lsc`
* `PaperLib.Analysis.IncompressibleNavierStokesRegularity.exists_subseq_weak_velGrad`
* `PaperLib.Analysis.IncompressibleNavierStokesRegularity.exists_convex_comb_velGrad_close`

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2010 (`doi:10.1007/978-0-387-70914-7`).
* K. Yosida, *Functional Analysis*, Springer, 1965 (`doi:10.1007/978-3-642-52814-9`).
* F. Lin, *A new proof of the Caffarelli–Kohn–Nirenberg theorem*, Comm. Pure Appl. Math. 51
  (1998), 241–257 (`doi:10.1002/(sici)1097-0312(199803)51:3<241::aid-cpa2>3.0.co;2-a`).
-/

public section

noncomputable section

namespace PaperLib.Analysis.IncompressibleNavierStokesRegularity

open Filter IncompressibleNavierStokes MeasureTheory Metric Set Topology
open PaperLib.Analysis.Normed.Lp

private lemma continuous_uncurry_velGrad :
    Continuous (fun M : VelGrad3 ↦ Function.uncurry M) :=
  continuous_pi fun p : Fin 3 × Fin 3 ↦ (continuous_apply p.2).comp (continuous_apply p.1)

private lemma continuous_curry_velGrad :
    Continuous (fun M : Fin 3 × Fin 3 → ℝ ↦ Function.curry M) :=
  continuous_pi fun i : Fin 3 ↦ continuous_pi fun j : Fin 3 ↦ continuous_apply (i, j)

private lemma velGradNormSq_eq_sum_uncurry (M : VelGrad3) :
    velGradNormSq M = ∑ p : Fin 3 × Fin 3, (Function.uncurry M p) ^ 2 := by
  rw [velGradNormSq_apply]
  exact (Fintype.sum_prod_type fun p : Fin 3 × Fin 3 ↦ M p.1 p.2 ^ 2).symm

private lemma uncurry_velGrad_aestronglyMeasurable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : α → VelGrad3} (hFm : AEStronglyMeasurable F μ) :
    AEStronglyMeasurable (fun z ↦ Function.uncurry (F z)) μ :=
  continuous_uncurry_velGrad.comp_aestronglyMeasurable hFm

private lemma uncurry_velGrad_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : α → VelGrad3} (hFint : Integrable (fun z ↦ velGradNormSq (F z)) μ) :
    Integrable (fun z ↦ ∑ p : Fin 3 × Fin 3, Function.uncurry (F z) p ^ 2) μ := by
  simpa only [velGradNormSq_eq_sum_uncurry] using hFint

/-- Weighted lower semicontinuity of `velGradNormSq` under entrywise weak $L^2(\mu)$
convergence. -/
theorem velGradNormSq_weighted_lsc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {G : ℕ → α → VelGrad3} {H : α → VelGrad3} {w : α → ℝ} {M_w : ℝ} {a : ℕ → ℝ} {L : ℝ}
    (hGm : ∀ k, AEStronglyMeasurable (G k) μ)
    (hGint : ∀ k, Integrable (fun z ↦ velGradNormSq (G k z)) μ)
    (hHm : AEStronglyMeasurable H μ)
    (hHint : Integrable (fun z ↦ velGradNormSq (H z)) μ)
    (hweak : ∀ i j : Fin 3, ∀ h : α → ℝ, MemLp h 2 μ →
      Tendsto (fun k ↦ ∫ z, G k z i j * h z ∂μ) atTop (𝓝 (∫ z, H z i j * h z ∂μ)))
    (hw_m : AEStronglyMeasurable w μ) (hw_nn : ∀ᵐ z ∂μ, 0 ≤ w z)
    (hw_bd : ∀ᵐ z ∂μ, w z ≤ M_w)
    (ha : Tendsto a atTop (𝓝 L))
    (hle : ∀ᶠ k in atTop, ∫ z, w z * velGradNormSq (G k z) ∂μ ≤ a k) :
    ∫ z, w z * velGradNormSq (H z) ∂μ ≤ L := by
  have h := sum_sq_weighted_lsc (fun k ↦ uncurry_velGrad_aestronglyMeasurable (hGm k))
    (fun k ↦ uncurry_velGrad_integrable (hGint k)) (uncurry_velGrad_aestronglyMeasurable hHm)
    (uncurry_velGrad_integrable hHint) (fun p h hh ↦ hweak p.1 p.2 h hh)
    hw_m hw_nn hw_bd ha (hle.mono fun k hk ↦ by simpa only [velGradNormSq_eq_sum_uncurry] using hk)
  simpa only [velGradNormSq_eq_sum_uncurry] using h

/-- Set-integral lower semicontinuity of `velGradNormSq` on any measurable subset $E$. -/
theorem velGradNormSq_setIntegral_lsc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {G : ℕ → α → VelGrad3} {H : α → VelGrad3} {E : Set α} {c : ℝ}
    (hE : MeasurableSet E)
    (hGm : ∀ k, AEStronglyMeasurable (G k) μ)
    (hGint : ∀ k, Integrable (fun z ↦ velGradNormSq (G k z)) μ)
    (hHm : AEStronglyMeasurable H μ)
    (hHint : Integrable (fun z ↦ velGradNormSq (H z)) μ)
    (hweak : ∀ i j : Fin 3, ∀ h : α → ℝ, MemLp h 2 μ →
      Tendsto (fun k ↦ ∫ z, G k z i j * h z ∂μ) atTop (𝓝 (∫ z, H z i j * h z ∂μ)))
    (hle : ∀ᶠ k in atTop, ∫ z in E, velGradNormSq (G k z) ∂μ ≤ c) :
    ∫ z in E, velGradNormSq (H z) ∂μ ≤ c := by
  have h := sum_sq_setIntegral_lsc hE (fun k ↦ uncurry_velGrad_aestronglyMeasurable (hGm k))
    (fun k ↦ uncurry_velGrad_integrable (hGint k)) (uncurry_velGrad_aestronglyMeasurable hHm)
    (uncurry_velGrad_integrable hHint) (fun p h hh ↦ hweak p.1 p.2 h hh)
    (hle.mono fun k hk ↦ by simpa only [velGradNormSq_eq_sum_uncurry] using hk)
  simpa only [velGradNormSq_eq_sum_uncurry] using h

/-- Weak sequential compactness for `VelGrad3`-valued $L^2(\mu)$ sequences. -/
theorem exists_subseq_weak_velGrad {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsSeparable μ] {G : ℕ → α → VelGrad3} {C : ℝ}
    (hGm : ∀ k, AEStronglyMeasurable (G k) μ)
    (hGint : ∀ k, Integrable (fun z ↦ velGradNormSq (G k z)) μ)
    (hbd : ∀ k, ∫ z, velGradNormSq (G k z) ∂μ ≤ C) :
    ∃ (φ : ℕ → ℕ) (H : α → VelGrad3), StrictMono φ ∧
      AEStronglyMeasurable H μ ∧
      Integrable (fun z ↦ velGradNormSq (H z)) μ ∧
      (∫ z, velGradNormSq (H z) ∂μ) ≤ C ∧
      ∀ i j : Fin 3, ∀ h : α → ℝ, MemLp h 2 μ →
        Tendsto (fun k ↦ ∫ z, G (φ k) z i j * h z ∂μ) atTop (𝓝 (∫ z, H z i j * h z ∂μ)) := by
  obtain ⟨φ, H', hφ_mono, hH'm, hH'int, hH'le, hweak'⟩ := exists_subseq_weak_l2_pi
    (fun k ↦ uncurry_velGrad_aestronglyMeasurable (hGm k))
    (fun k ↦ uncurry_velGrad_integrable (hGint k))
    (fun k ↦ by simpa only [velGradNormSq_eq_sum_uncurry] using hbd k)
  let H : α → VelGrad3 := fun z ↦ Function.curry (H' z)
  have hH_eq : ∀ z, velGradNormSq (H z) = ∑ p : Fin 3 × Fin 3, H' z p ^ 2 := fun z ↦ by
    simpa only [H, Function.uncurry_curry] using velGradNormSq_eq_sum_uncurry (H z)
  refine ⟨φ, H, hφ_mono, continuous_curry_velGrad.comp_aestronglyMeasurable hH'm,
    by simpa only [hH_eq] using hH'int, by simpa only [hH_eq] using hH'le,
    fun i j h hh ↦ hweak' (i, j) h hh⟩

/-- **Mazur's lemma** for entrywise weak $L^2(\mu)$ convergence of `VelGrad3`-valued sequences:
for every tail cutoff `N` and `ε > 0`, there is a finite convex combination of `{G k : k ≥ N}`
within `ε` of `H` in squared $L^2(\mu)$-Hilbert–Schmidt norm. -/
theorem exists_convex_comb_velGrad_close {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {G : ℕ → α → VelGrad3} {H : α → VelGrad3}
    (hGm : ∀ k, AEStronglyMeasurable (G k) μ)
    (hGint : ∀ k, Integrable (fun z ↦ velGradNormSq (G k z)) μ)
    (hHm : AEStronglyMeasurable H μ)
    (hHint : Integrable (fun z ↦ velGradNormSq (H z)) μ)
    (hweak : ∀ i j : Fin 3, ∀ h : α → ℝ, MemLp h 2 μ →
      Tendsto (fun k ↦ ∫ z, G k z i j * h z ∂μ) atTop (𝓝 (∫ z, H z i j * h z ∂μ)))
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset ℕ) (c : ℕ → ℝ),
      (∀ k ∈ F, N ≤ k) ∧ (∀ k ∈ F, 0 ≤ c k) ∧ (∑ k ∈ F, c k = 1) ∧
      ∫ z, velGradNormSq (fun i j ↦ (∑ k ∈ F, c k * G k z i j) - H z i j) ∂μ < ε := by
  obtain ⟨F, c, hN, hnn, hsum, hlt⟩ := exists_convex_comb_l2_pi_close
    (fun k ↦ uncurry_velGrad_aestronglyMeasurable (hGm k))
    (fun k ↦ uncurry_velGrad_integrable (hGint k)) (uncurry_velGrad_aestronglyMeasurable hHm)
    (uncurry_velGrad_integrable hHint) (fun p h hh ↦ hweak p.1 p.2 h hh) N hε
  refine ⟨F, c, hN, hnn, hsum, ?_⟩
  have heq : (fun z ↦ velGradNormSq (fun i j ↦ (∑ k ∈ F, c k * G k z i j) - H z i j)) =
      fun z ↦ ∑ p : Fin 3 × Fin 3,
        ((∑ k ∈ F, c k * Function.uncurry (G k z) p) - Function.uncurry (H z) p) ^ 2 := by
    ext z
    rw [velGradNormSq_eq_sum_uncurry]
    rfl
  rwa [heq]

end PaperLib.Analysis.IncompressibleNavierStokesRegularity

end
