/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.DuVal.CartanInverse
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Harmonic.HarmonicContOnCl
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.PDE.GreenFunction.Planar
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.FiniteAtlas
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

/-!
# Singular Planar and Closed-Surface Toda Systems

Foundational definitions, symmetries, blow-up notions, closed-surface formulations, and canonical
cited analytic PDE statements for singular Toda systems in `ℂ` and on closed 2D Riemannian
manifolds: distributional planar Toda systems (`IsSingularTodaSolOn`, `IsOriginSingularTodaSolOn`,
`IsEntireSingularTodaSol`, `IsEntireOriginTodaSol`), blow-up/decay/local mass
(`IsIsolatedOriginBlowUp`, `HasFastDecayOn`, `HasSlowDecayOn`, `diskMass`, `HasLocalMassAt`),
closed-surface normalized Toda PDE (`effectiveTodaWeight`, `IsClosedSurfaceGreenFn`,
`IsNormalizedManifoldTodaSol`), cited external analytic PDE statements, and non-vacuity witnesses.

## Main declarations

* `TauCeti.PDE.IsSingularTodaSolOn`, `TauCeti.PDE.IsOriginSingularTodaSolOn`,
  `TauCeti.PDE.IsEntireSingularTodaSol`, `TauCeti.PDE.IsEntireOriginTodaSol` (`.reindex`, `.fold`).
* `TauCeti.PDE.IsIsolatedOriginBlowUp` (`.fold`), `TauCeti.PDE.HasFastDecayOn`,
  `TauCeti.PDE.HasSlowDecayOn`, `TauCeti.PDE.not_hasFastDecayOn_and_hasSlowDecayOn`,
  `TauCeti.PDE.diskMass`, `TauCeti.PDE.HasLocalMassAt` (`.unique`, `.fold`).
* `TauCeti.PDE.effectiveTodaWeight`, `TauCeti.PDE.IsClosedSurfaceGreenFn`,
  `TauCeti.PDE.IsNormalizedManifoldTodaSol`.
* `TauCeti.PDE.LinWeiYeEntireMassAStatement`, `TauCeti.PDE.LinYangZhongEntireMassAStatement`,
  `TauCeti.PDE.LinYangZhongEntireMassCStatement`, `TauCeti.PDE.IsTodaScalingStep`,
  `TauCeti.PDE.PlanarTodaBubbleTreeStatement`, `TauCeti.PDE.IsBubblingRescaledAt`,
  `TauCeti.PDE.PlanarTodaSelectionStatement`, `TauCeti.PDE.ClosedSurfaceTodaLocalizationStatement`.
-/

@[expose] public section

noncomputable section

open Bundle Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions Manifold

namespace TauCeti.PDE

/-! ### 1. Distributional Singular Toda Systems on Open Subsets of `ℂ` -/

section PlanarSingularToda

/-- Distributional solution `u : Fin m → ℂ → ℝ` on `U : Opens ℂ` to the singular Toda
system `Δ u_i + ∑ j, K i j * exp (u j) = 4π ∑ ℓ, α ℓ i δ_{pts ℓ}`. -/
def IsSingularTodaSolOn {m N : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (U : Opens ℂ)
    (pts : Fin N → ℂ) (α : Fin N → Fin m → ℝ) (u : Fin m → ℂ → ℝ) : Prop :=
  (∀ i, LocallyIntegrableOn (u i) U) ∧
  (∀ i, LocallyIntegrableOn (fun z ↦ Real.exp (u i z)) U) ∧
  (∀ i, ContDiffOn ℝ 2 (u i) ((U : Set ℂ) \ Set.range pts)) ∧
  (∀ i, ∀ φ : 𝓓(U, ℝ), (∫ z, Δ (φ : ℂ → ℝ) z * u i z) +
      (∫ z, φ z * (∑ j : Fin m, K i j * Real.exp (u j z))) =
    4 * Real.pi * ∑ ℓ : Fin N, α ℓ i * φ (pts ℓ))

theorem isSingularTodaSolOn_def {m N : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (U : Opens ℂ)
    (pts : Fin N → ℂ) (α : Fin N → Fin m → ℝ) (u : Fin m → ℂ → ℝ) :
    IsSingularTodaSolOn K U pts α u = ((∀ i, LocallyIntegrableOn (u i) U) ∧
      (∀ i, LocallyIntegrableOn (fun z ↦ Real.exp (u i z)) U) ∧
      (∀ i, ContDiffOn ℝ 2 (u i) ((U : Set ℂ) \ Set.range pts)) ∧
      (∀ i, ∀ φ : 𝓓(U, ℝ), (∫ z, Δ (φ : ℂ → ℝ) z * u i z) +
        (∫ z, φ z * (∑ j : Fin m, K i j * Real.exp (u j z))) =
        4 * Real.pi * ∑ ℓ : Fin N, α ℓ i * φ (pts ℓ))) := rfl

@[simp, grind =] theorem isSingularTodaSolOn_iff {m N : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (U : Opens ℂ) (pts : Fin N → ℂ) (α : Fin N → Fin m → ℝ) (u : Fin m → ℂ → ℝ) :
    IsSingularTodaSolOn K U pts α u ↔ (∀ i, LocallyIntegrableOn (u i) U) ∧
      (∀ i, LocallyIntegrableOn (fun z ↦ Real.exp (u i z)) U) ∧
      (∀ i, ContDiffOn ℝ 2 (u i) ((U : Set ℂ) \ Set.range pts)) ∧
      (∀ i, ∀ φ : 𝓓(U, ℝ), (∫ z, Δ (φ : ℂ → ℝ) z * u i z) +
        (∫ z, φ z * (∑ j : Fin m, K i j * Real.exp (u j z))) =
        4 * Real.pi * ∑ ℓ : Fin N, α ℓ i * φ (pts ℓ)) := Iff.rfl

/-- Reindexing components by `e : Fin m ≃ Fin m` yields a solution for `K.submatrix e e`. -/
theorem IsSingularTodaSolOn.reindex {m N : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} {U : Opens ℂ}
    {pts : Fin N → ℂ} {α : Fin N → Fin m → ℝ} {u : Fin m → ℂ → ℝ}
    (h : IsSingularTodaSolOn K U pts α u) (e : Fin m ≃ Fin m) :
    IsSingularTodaSolOn (K.submatrix e e) U pts (fun ℓ i ↦ α ℓ (e i)) (u ∘ e) := by
  rcases h with ⟨hloc, hexp, hcd, hweak⟩
  refine ⟨fun i ↦ hloc (e i), fun i ↦ hexp (e i), fun i ↦ hcd (e i), fun i φ ↦ ?_⟩
  have hsum : ∀ z : ℂ, ∑ j : Fin m, K.submatrix e e i j * Real.exp (u (e j) z) =
      ∑ j : Fin m, K (e i) j * Real.exp (u j z) := fun z ↦ by
    simpa [Matrix.submatrix_apply] using Equiv.sum_comp e (fun j ↦ K (e i) j * Real.exp (u j z))
  simp_rw [Function.comp_apply]
  have hint : (∫ z, φ z * ∑ j : Fin m, K.submatrix e e i j * Real.exp (u (e j) z)) =
      ∫ z, φ z * ∑ j : Fin m, K (e i) j * Real.exp (u j z) :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ congrArg (φ z * ·) (hsum z))
  rw [hint]; exact hweak (e i) φ

/-- Folding a singular Toda solution along `ψ : Fin m' → Fin m` when
`∑ j', K' i j' * f (ψ j') = ∑ j, K (ψ i) j * f j` for every `i` and `f`. -/
theorem IsSingularTodaSolOn.fold {m m' N : ℕ} {K : Matrix (Fin m) (Fin m) ℝ}
    {K' : Matrix (Fin m') (Fin m') ℝ} {U : Opens ℂ} {pts : Fin N → ℂ}
    {α : Fin N → Fin m → ℝ} {u : Fin m → ℂ → ℝ} (ψ : Fin m' → Fin m)
    (hK : ∀ i (f : Fin m → ℝ), ∑ j' : Fin m', K' i j' * f (ψ j') = ∑ j : Fin m, K (ψ i) j * f j)
    (h : IsSingularTodaSolOn K U pts α u) :
    IsSingularTodaSolOn K' U pts (fun ℓ i ↦ α ℓ (ψ i)) (u ∘ ψ) := by
  rcases h with ⟨hloc, hexp, hcd, hweak⟩
  refine ⟨fun i ↦ hloc (ψ i), fun i ↦ hexp (ψ i), fun i ↦ hcd (ψ i), fun i φ ↦ ?_⟩
  simp_rw [Function.comp_apply]
  have hint : (∫ z, φ z * ∑ j' : Fin m', K' i j' * Real.exp (u (ψ j') z)) =
      ∫ z, φ z * ∑ j : Fin m, K (ψ i) j * Real.exp (u j z) :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦
      congrArg (φ z * ·) (hK i (fun j ↦ Real.exp (u j z))))
  rw [hint]; exact hweak (ψ i) φ

/-- A singular Toda solution on `U : Opens ℂ` with a single Dirac singularity at `0`. -/
def IsOriginSingularTodaSolOn {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (U : Opens ℂ)
    (α : Fin m → ℝ) (u : Fin m → ℂ → ℝ) : Prop :=
  IsSingularTodaSolOn K U (fun _ : Fin 1 ↦ (0 : ℂ)) (fun _ ↦ α) u

theorem isOriginSingularTodaSolOn_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (U : Opens ℂ)
    (α : Fin m → ℝ) (u : Fin m → ℂ → ℝ) : IsOriginSingularTodaSolOn K U α u =
      IsSingularTodaSolOn K U (fun _ : Fin 1 ↦ (0 : ℂ)) (fun _ ↦ α) u := rfl

@[simp, grind =] theorem isOriginSingularTodaSolOn_iff {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (U : Opens ℂ) (α : Fin m → ℝ) (u : Fin m → ℂ → ℝ) : IsOriginSingularTodaSolOn K U α u ↔
      IsSingularTodaSolOn K U (fun _ : Fin 1 ↦ (0 : ℂ)) (fun _ ↦ α) u := Iff.rfl

/-- Reindexing an origin-singular Toda solution by `e : Fin m ≃ Fin m`. -/
theorem IsOriginSingularTodaSolOn.reindex {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} {U : Opens ℂ}
    {α : Fin m → ℝ} {u : Fin m → ℂ → ℝ} (h : IsOriginSingularTodaSolOn K U α u)
    (e : Fin m ≃ Fin m) : IsOriginSingularTodaSolOn (K.submatrix e e) U (α ∘ e) (u ∘ e) :=
  IsSingularTodaSolOn.reindex h e

/-- Folding an origin-singular Toda solution along `ψ : Fin m' → Fin m`. -/
theorem IsOriginSingularTodaSolOn.fold {m m' : ℕ} {K : Matrix (Fin m) (Fin m) ℝ}
    {K' : Matrix (Fin m') (Fin m') ℝ} {U : Opens ℂ} {α : Fin m → ℝ} {u : Fin m → ℂ → ℝ}
    (ψ : Fin m' → Fin m)
    (hK : ∀ i (f : Fin m → ℝ), ∑ j' : Fin m', K' i j' * f (ψ j') = ∑ j : Fin m, K (ψ i) j * f j)
    (h : IsOriginSingularTodaSolOn K U α u) : IsOriginSingularTodaSolOn K' U (α ∘ ψ) (u ∘ ψ) :=
  IsSingularTodaSolOn.fold ψ hK h

/-- An entire finite-mass singular Toda solution on `ℂ` with singular points `pts`. -/
def IsEntireSingularTodaSol {m N : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (pts : Fin N → ℂ)
    (α : Fin N → Fin m → ℝ) (u : Fin m → ℂ → ℝ) : Prop :=
  IsSingularTodaSolOn K (⊤ : Opens ℂ) pts α u ∧ ∀ i, Integrable (fun z ↦ Real.exp (u i z))

theorem isEntireSingularTodaSol_def {m N : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (pts : Fin N → ℂ) (α : Fin N → Fin m → ℝ) (u : Fin m → ℂ → ℝ) :
    IsEntireSingularTodaSol K pts α u = (IsSingularTodaSolOn K (⊤ : Opens ℂ) pts α u ∧
      ∀ i, Integrable (fun z ↦ Real.exp (u i z))) := rfl

@[simp, grind =] theorem isEntireSingularTodaSol_iff {m N : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (pts : Fin N → ℂ) (α : Fin N → Fin m → ℝ) (u : Fin m → ℂ → ℝ) :
    IsEntireSingularTodaSol K pts α u ↔ IsSingularTodaSolOn K (⊤ : Opens ℂ) pts α u ∧
      ∀ i, Integrable (fun z ↦ Real.exp (u i z)) := Iff.rfl

/-- Reindexing an entire finite-mass singular Toda solution by `e : Fin m ≃ Fin m`. -/
theorem IsEntireSingularTodaSol.reindex {m N : ℕ} {K : Matrix (Fin m) (Fin m) ℝ}
    {pts : Fin N → ℂ} {α : Fin N → Fin m → ℝ} {u : Fin m → ℂ → ℝ}
    (h : IsEntireSingularTodaSol K pts α u) (e : Fin m ≃ Fin m) :
    IsEntireSingularTodaSol (K.submatrix e e) pts (fun ℓ i ↦ α ℓ (e i)) (u ∘ e) :=
  ⟨h.1.reindex e, fun i ↦ h.2 (e i)⟩

/-- Folding an entire finite-mass singular Toda solution along `ψ : Fin m' → Fin m`. -/
theorem IsEntireSingularTodaSol.fold {m m' N : ℕ} {K : Matrix (Fin m) (Fin m) ℝ}
    {K' : Matrix (Fin m') (Fin m') ℝ} {pts : Fin N → ℂ} {α : Fin N → Fin m → ℝ}
    {u : Fin m → ℂ → ℝ} (ψ : Fin m' → Fin m)
    (hK : ∀ i (f : Fin m → ℝ), ∑ j' : Fin m', K' i j' * f (ψ j') = ∑ j : Fin m, K (ψ i) j * f j)
    (h : IsEntireSingularTodaSol K pts α u) :
    IsEntireSingularTodaSol K' pts (fun ℓ i ↦ α ℓ (ψ i)) (u ∘ ψ) :=
  ⟨h.1.fold ψ hK, fun i ↦ h.2 (ψ i)⟩

/-- An entire finite-mass singular Toda solution on `ℂ` with a single singularity at `0`. -/
def IsEntireOriginTodaSol {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (α : Fin m → ℝ)
    (u : Fin m → ℂ → ℝ) : Prop :=
  IsOriginSingularTodaSolOn K (⊤ : Opens ℂ) α u ∧ ∀ i, Integrable (fun z ↦ Real.exp (u i z))

theorem isEntireOriginTodaSol_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (α : Fin m → ℝ)
    (u : Fin m → ℂ → ℝ) : IsEntireOriginTodaSol K α u =
      (IsOriginSingularTodaSolOn K (⊤ : Opens ℂ) α u ∧
        ∀ i, Integrable (fun z ↦ Real.exp (u i z))) := rfl

@[simp, grind =] theorem isEntireOriginTodaSol_iff {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (α : Fin m → ℝ) (u : Fin m → ℂ → ℝ) : IsEntireOriginTodaSol K α u ↔
      IsOriginSingularTodaSolOn K (⊤ : Opens ℂ) α u ∧
        ∀ i, Integrable (fun z ↦ Real.exp (u i z)) := Iff.rfl

/-- Reindexing an entire finite-mass origin-singular Toda solution by `e : Fin m ≃ Fin m`. -/
theorem IsEntireOriginTodaSol.reindex {m : ℕ} {K : Matrix (Fin m) (Fin m) ℝ} {α : Fin m → ℝ}
    {u : Fin m → ℂ → ℝ} (h : IsEntireOriginTodaSol K α u) (e : Fin m ≃ Fin m) :
    IsEntireOriginTodaSol (K.submatrix e e) (α ∘ e) (u ∘ e) :=
  ⟨h.1.reindex e, fun i ↦ h.2 (e i)⟩

/-- Folding an entire finite-mass origin-singular Toda solution along `ψ : Fin m' → Fin m`. -/
theorem IsEntireOriginTodaSol.fold {m m' : ℕ} {K : Matrix (Fin m) (Fin m) ℝ}
    {K' : Matrix (Fin m') (Fin m') ℝ} {α : Fin m → ℝ} {u : Fin m → ℂ → ℝ} (ψ : Fin m' → Fin m)
    (hK : ∀ i (f : Fin m → ℝ), ∑ j' : Fin m', K' i j' * f (ψ j') = ∑ j : Fin m, K (ψ i) j * f j)
    (h : IsEntireOriginTodaSol K α u) : IsEntireOriginTodaSol K' (α ∘ ψ) (u ∘ ψ) :=
  ⟨h.1.fold ψ hK, fun i ↦ h.2 (ψ i)⟩

end PlanarSingularToda

/-! ### 2. Isolated Origin Blow-Up, Fast/Slow Decay, and Local Mass -/

section BlowUpAndLocalMass

/-- Isolated blow-up conditions at `0 ∈ B_1(0)` for `u : ℕ → Fin m → ℂ → ℝ`. -/
def IsIsolatedOriginBlowUp {m : ℕ} (α : Fin m → ℝ) (u : ℕ → Fin m → ℂ → ℝ) : Prop :=
  (∀ M : ℝ, ∃ K₀, ∀ k ≥ K₀, ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
      M ≤ u k i z - 2 * α i * Real.log ‖z‖) ∧
  (∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball (0 : ℂ) 1 \ {0} →
      ∃ C, ∀ k i, ∀ z ∈ K, u k i z ≤ C) ∧
  (∃ C, ∀ k i, ∀ x ∈ Metric.sphere (0 : ℂ) 1, ∀ y ∈ Metric.sphere (0 : ℂ) 1,
      |u k i x - u k i y| ≤ C) ∧
  (∃ C, ∀ k i, IntegrableOn (fun z ↦ Real.exp (u k i z)) (Metric.ball (0 : ℂ) 1) ∧
      ∫ z in Metric.ball (0 : ℂ) 1, Real.exp (u k i z) ≤ C)

theorem isIsolatedOriginBlowUp_def {m : ℕ} (α : Fin m → ℝ) (u : ℕ → Fin m → ℂ → ℝ) :
    IsIsolatedOriginBlowUp α u =
      ((∀ M : ℝ, ∃ K₀, ∀ k ≥ K₀, ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
          M ≤ u k i z - 2 * α i * Real.log ‖z‖) ∧
        (∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball (0 : ℂ) 1 \ {0} →
          ∃ C, ∀ k i, ∀ z ∈ K, u k i z ≤ C) ∧
        (∃ C, ∀ k i, ∀ x ∈ Metric.sphere (0 : ℂ) 1, ∀ y ∈ Metric.sphere (0 : ℂ) 1,
          |u k i x - u k i y| ≤ C) ∧
        (∃ C, ∀ k i, IntegrableOn (fun z ↦ Real.exp (u k i z)) (Metric.ball (0 : ℂ) 1) ∧
          ∫ z in Metric.ball (0 : ℂ) 1, Real.exp (u k i z) ≤ C)) := rfl

@[simp, grind =] theorem isIsolatedOriginBlowUp_iff {m : ℕ} (α : Fin m → ℝ)
    (u : ℕ → Fin m → ℂ → ℝ) : IsIsolatedOriginBlowUp α u ↔
      (∀ M : ℝ, ∃ K₀, ∀ k ≥ K₀, ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
          M ≤ u k i z - 2 * α i * Real.log ‖z‖) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball (0 : ℂ) 1 \ {0} →
          ∃ C, ∀ k i, ∀ z ∈ K, u k i z ≤ C) ∧
      (∃ C, ∀ k i, ∀ x ∈ Metric.sphere (0 : ℂ) 1, ∀ y ∈ Metric.sphere (0 : ℂ) 1,
          |u k i x - u k i y| ≤ C) ∧
      (∃ C, ∀ k i, IntegrableOn (fun z ↦ Real.exp (u k i z)) (Metric.ball (0 : ℂ) 1) ∧
          ∫ z in Metric.ball (0 : ℂ) 1, Real.exp (u k i z) ≤ C) := Iff.rfl

/-- Surjective folding preserves `IsIsolatedOriginBlowUp`. -/
theorem IsIsolatedOriginBlowUp.fold {m m' : ℕ} {α : Fin m → ℝ} {u : ℕ → Fin m → ℂ → ℝ}
    (ψ : Fin m' → Fin m) (hψ : Function.Surjective ψ) (h : IsIsolatedOriginBlowUp α u) :
    IsIsolatedOriginBlowUp (α ∘ ψ) (fun k ↦ u k ∘ ψ) := by
  rcases h with ⟨hblow, hcomp, hosc, hmass⟩
  refine ⟨fun M ↦ ?_, fun K hK hKsub ↦ ?_, ?_, ?_⟩
  · obtain ⟨K₀, hK₀⟩ := hblow M; refine ⟨K₀, fun k hk ↦ ?_⟩
    obtain ⟨i, z, hz, hM⟩ := hK₀ k hk; obtain ⟨i', rfl⟩ := hψ i; exact ⟨i', z, hz, hM⟩
  · obtain ⟨C, hC⟩ := hcomp K hK hKsub; exact ⟨C, fun k i' z hz ↦ hC k (ψ i') z hz⟩
  · obtain ⟨C, hC⟩ := hosc; exact ⟨C, fun k i' x hx y hy ↦ hC k (ψ i') x hx y hy⟩
  · obtain ⟨C, hC⟩ := hmass; exact ⟨C, fun k i' ↦ hC k (ψ i')⟩

/-- Fast decay of `u : ℕ → ℂ → ℝ` on `∂B(x k, r k)`. -/
def HasFastDecayOn (u : ℕ → ℂ → ℝ) (x : ℕ → ℂ) (r : ℕ → ℝ) : Prop :=
  ∃ N : ℕ → ℝ, Filter.Tendsto N Filter.atTop Filter.atTop ∧
    ∀ k, ∀ z ∈ Metric.sphere (x k) (r k), u k z + 2 * Real.log ‖z - x k‖ ≤ -N k

theorem hasFastDecayOn_def (u : ℕ → ℂ → ℝ) (x : ℕ → ℂ) (r : ℕ → ℝ) :
    HasFastDecayOn u x r = (∃ N : ℕ → ℝ, Filter.Tendsto N Filter.atTop Filter.atTop ∧
      ∀ k, ∀ z ∈ Metric.sphere (x k) (r k), u k z + 2 * Real.log ‖z - x k‖ ≤ -N k) := rfl

@[simp, grind =] theorem hasFastDecayOn_iff (u : ℕ → ℂ → ℝ) (x : ℕ → ℂ) (r : ℕ → ℝ) :
    HasFastDecayOn u x r ↔ ∃ N : ℕ → ℝ, Filter.Tendsto N Filter.atTop Filter.atTop ∧
      ∀ k, ∀ z ∈ Metric.sphere (x k) (r k), u k z + 2 * Real.log ‖z - x k‖ ≤ -N k := Iff.rfl

/-- Slow decay of `u : ℕ → ℂ → ℝ` on `∂B(x k, r k)`. -/
def HasSlowDecayOn (u : ℕ → ℂ → ℝ) (x : ℕ → ℂ) (r : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k, ∀ z ∈ Metric.sphere (x k) (r k), -C ≤ u k z + 2 * Real.log ‖z - x k‖

theorem hasSlowDecayOn_def (u : ℕ → ℂ → ℝ) (x : ℕ → ℂ) (r : ℕ → ℝ) : HasSlowDecayOn u x r =
    (∃ C : ℝ, 0 < C ∧
      ∀ k, ∀ z ∈ Metric.sphere (x k) (r k), -C ≤ u k z + 2 * Real.log ‖z - x k‖) := rfl

@[simp, grind =] theorem hasSlowDecayOn_iff (u : ℕ → ℂ → ℝ) (x : ℕ → ℂ) (r : ℕ → ℝ) :
    HasSlowDecayOn u x r ↔ ∃ C : ℝ, 0 < C ∧
      ∀ k, ∀ z ∈ Metric.sphere (x k) (r k), -C ≤ u k z + 2 * Real.log ‖z - x k‖ := Iff.rfl

/-- On circles of positive radii `r k > 0`, fast decay and slow decay are incompatible. -/
theorem not_hasFastDecayOn_and_hasSlowDecayOn {u : ℕ → ℂ → ℝ} {x : ℕ → ℂ} {r : ℕ → ℝ}
    (hr : ∀ k, 0 < r k) : ¬ (HasFastDecayOn u x r ∧ HasSlowDecayOn u x r) := by
  rintro ⟨⟨N, hN, hfast⟩, ⟨C, _, hslow⟩⟩
  obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.1 hN (C + 1)).exists
  let z : ℂ := x k + (r k : ℂ)
  have hz : z ∈ Metric.sphere (x k) (r k) := by
    simp only [Metric.mem_sphere, Complex.dist_eq, z, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hr k)]
  linarith [hfast k z hz, hslow k z hz]

/-- The normalized disk mass `(2π)⁻¹ ∫_{B(x₀, r)} exp(u(z)) dz`. -/
def diskMass (r : ℝ) (x₀ : ℂ) (u : ℂ → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ z in Metric.ball x₀ r, Real.exp (u z)

theorem diskMass_def (r : ℝ) (x₀ : ℂ) (u : ℂ → ℝ) :
    diskMass r x₀ u = (2 * Real.pi)⁻¹ * ∫ z in Metric.ball x₀ r, Real.exp (u z) := rfl

@[simp, grind =] theorem diskMass_nonpos {r : ℝ} (hr : r ≤ 0) (x₀ : ℂ) (u : ℂ → ℝ) :
    diskMass r x₀ u = 0 := by simp [diskMass, Metric.ball_eq_empty.2 hr]

/-- Local mass vector `σ : Fin m → ℝ` of `u : ℕ → Fin m → ℂ → ℝ` at the origin. -/
def HasLocalMassAt {m : ℕ} (u : ℕ → Fin m → ℂ → ℝ) (σ : Fin m → ℝ) : Prop :=
  ∀ i, ∃ L : ℝ → ℝ,
    (∀ r ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto (fun k ↦ diskMass r 0 (u k i)) Filter.atTop (nhds (L r))) ∧
    Filter.Tendsto L (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ i))

theorem hasLocalMassAt_def {m : ℕ} (u : ℕ → Fin m → ℂ → ℝ) (σ : Fin m → ℝ) :
    HasLocalMassAt u σ = (∀ i, ∃ L : ℝ → ℝ,
      (∀ r ∈ Set.Ioo (0 : ℝ) 1,
        Filter.Tendsto (fun k ↦ diskMass r 0 (u k i)) Filter.atTop (nhds (L r))) ∧
      Filter.Tendsto L (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ i))) := rfl

@[simp, grind =] theorem hasLocalMassAt_iff {m : ℕ} (u : ℕ → Fin m → ℂ → ℝ) (σ : Fin m → ℝ) :
    HasLocalMassAt u σ ↔ ∀ i, ∃ L : ℝ → ℝ,
      (∀ r ∈ Set.Ioo (0 : ℝ) 1,
        Filter.Tendsto (fun k ↦ diskMass r 0 (u k i)) Filter.atTop (nhds (L r))) ∧
      Filter.Tendsto L (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ i)) := Iff.rfl

/-- The local mass vector at the origin is uniquely determined whenever it exists. -/
theorem HasLocalMassAt.unique {m : ℕ} {u : ℕ → Fin m → ℂ → ℝ} {σ₁ σ₂ : Fin m → ℝ}
    (h₁ : HasLocalMassAt u σ₁) (h₂ : HasLocalMassAt u σ₂) : σ₁ = σ₂ := by
  funext i; obtain ⟨L₁, hL₁, hlim₁⟩ := h₁ i; obtain ⟨L₂, hL₂, hlim₂⟩ := h₂ i
  have hev : L₁ =ᶠ[nhdsWithin 0 (Set.Ioi 0)] L₂ :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun r hr ↦
      tendsto_nhds_unique (hL₁ r hr) (hL₂ r hr)
  exact tendsto_nhds_unique (hlim₁.congr' hev) hlim₂

/-- Folding a sequence along `ψ : Fin m' → Fin m` pulls back its local mass vector. -/
theorem HasLocalMassAt.fold {m m' : ℕ} {u : ℕ → Fin m → ℂ → ℝ} {σ : Fin m → ℝ}
    (ψ : Fin m' → Fin m) (h : HasLocalMassAt u σ) :
    HasLocalMassAt (fun k ↦ u k ∘ ψ) (σ ∘ ψ) := fun i' ↦ h (ψ i')

end BlowUpAndLocalMass

/-! ### 3. Normalized Toda PDE on Closed 2D Riemannian Manifolds -/

section ClosedManifoldToda

/-- Effective potential `h j x * exp (-4π ∑ p ∈ S, α p j * G x p)` after subtracting Green
singularities on `S`. -/
def effectiveTodaWeight {M : Type*} {m : ℕ} (h : Fin m → M → ℝ) (S : Finset M)
    (α : M → Fin m → ℝ) (G : M → M → ℝ) (j : Fin m) (x : M) : ℝ :=
  h j x * Real.exp (-4 * Real.pi * ∑ p ∈ S, α p j * G x p)

theorem effectiveTodaWeight_def {M : Type*} {m : ℕ} (h : Fin m → M → ℝ) (S : Finset M)
    (α : M → Fin m → ℝ) (G : M → M → ℝ) (j : Fin m) (x : M) :
    effectiveTodaWeight h S α G j x =
      h j x * Real.exp (-4 * Real.pi * ∑ p ∈ S, α p j * G x p) := rfl

@[simp, grind =] theorem effectiveTodaWeight_empty {M : Type*} {m : ℕ} (h : Fin m → M → ℝ)
    (α : M → Fin m → ℝ) (G : M → M → ℝ) (j : Fin m) (x : M) :
    effectiveTodaWeight h ∅ α G j x = h j x := by simp [effectiveTodaWeight]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- A mean-zero distributional Green function `G : M → M → ℝ` for `-Δ_g` on `(M, g)`. -/
def IsClosedSurfaceGreenFn (G : M → M → ℝ) : Prop :=
  0 < (TauCeti.riemannianVolume I M).real Set.univ ∧
  ∀ p : M, Integrable (fun x ↦ G x p) (TauCeti.riemannianVolume I M) ∧
    ∫ x, G x p ∂(TauCeti.riemannianVolume I M) = 0 ∧
    ∀ φ : C^∞⟮I, M; ℝ⟯,
      (∫ x, G x p * TauCeti.Manifold.laplaceBeltrami I φ x ∂(TauCeti.riemannianVolume I M)) +
        (φ p - ((TauCeti.riemannianVolume I M).real Set.univ)⁻¹ *
          ∫ x, φ x ∂(TauCeti.riemannianVolume I M)) = 0

theorem isClosedSurfaceGreenFn_def (G : M → M → ℝ) : IsClosedSurfaceGreenFn I G =
    (0 < (TauCeti.riemannianVolume I M).real Set.univ ∧
      ∀ p : M, Integrable (fun x ↦ G x p) (TauCeti.riemannianVolume I M) ∧
        ∫ x, G x p ∂(TauCeti.riemannianVolume I M) = 0 ∧
        ∀ φ : C^∞⟮I, M; ℝ⟯, (∫ x, G x p * TauCeti.Manifold.laplaceBeltrami I φ x
            ∂(TauCeti.riemannianVolume I M)) +
          (φ p - ((TauCeti.riemannianVolume I M).real Set.univ)⁻¹ *
            ∫ x, φ x ∂(TauCeti.riemannianVolume I M)) = 0) := rfl

@[simp, grind =] theorem isClosedSurfaceGreenFn_iff (G : M → M → ℝ) :
    IsClosedSurfaceGreenFn I G ↔ 0 < (TauCeti.riemannianVolume I M).real Set.univ ∧
      ∀ p : M, Integrable (fun x ↦ G x p) (TauCeti.riemannianVolume I M) ∧
        ∫ x, G x p ∂(TauCeti.riemannianVolume I M) = 0 ∧
        ∀ φ : C^∞⟮I, M; ℝ⟯, (∫ x, G x p * TauCeti.Manifold.laplaceBeltrami I φ x
            ∂(TauCeti.riemannianVolume I M)) +
          (φ p - ((TauCeti.riemannianVolume I M).real Set.univ)⁻¹ *
            ∫ x, φ x ∂(TauCeti.riemannianVolume I M)) = 0 := Iff.rfl

/-- Weak solution `u : Fin m → M → ℝ` of the normalized singular Toda system on `(M, g)`. -/
def IsNormalizedManifoldTodaSol {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (ρ : Fin m → ℝ)
    (h : Fin m → M → ℝ) (S : Finset M) (α : M → Fin m → ℝ) (G : M → M → ℝ)
    (u : Fin m → M → ℝ) : Prop :=
  0 < (TauCeti.riemannianVolume I M).real Set.univ ∧ (∀ i, Continuous (u i)) ∧
  (∀ i, ∫ x, u i x ∂(TauCeti.riemannianVolume I M) = 0) ∧
  (∀ j, Integrable (fun x ↦ effectiveTodaWeight h S α G j x * Real.exp (u j x))
    (TauCeti.riemannianVolume I M)) ∧
  (∀ j, 0 < ∫ x, effectiveTodaWeight h S α G j x * Real.exp (u j x)
    ∂(TauCeti.riemannianVolume I M)) ∧
  (∀ i, ∀ φ : C^∞⟮I, M; ℝ⟯,
    (∫ x, u i x * TauCeti.Manifold.laplaceBeltrami I φ x ∂(TauCeti.riemannianVolume I M)) +
      ∑ j : Fin m, K i j * ρ j *
        ((∫ x, effectiveTodaWeight h S α G j x * Real.exp (u j x) * φ x
            ∂(TauCeti.riemannianVolume I M)) /
          (∫ x, effectiveTodaWeight h S α G j x * Real.exp (u j x)
            ∂(TauCeti.riemannianVolume I M)) -
          ((TauCeti.riemannianVolume I M).real Set.univ)⁻¹ *
            ∫ x, φ x ∂(TauCeti.riemannianVolume I M)) = 0)

theorem isNormalizedManifoldTodaSol_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (ρ : Fin m → ℝ)
    (h : Fin m → M → ℝ) (S : Finset M) (α : M → Fin m → ℝ) (G : M → M → ℝ)
    (u : Fin m → M → ℝ) : IsNormalizedManifoldTodaSol I K ρ h S α G u =
      (0 < (TauCeti.riemannianVolume I M).real Set.univ ∧ (∀ i, Continuous (u i)) ∧
        (∀ i, ∫ x, u i x ∂(TauCeti.riemannianVolume I M) = 0) ∧
        (∀ j, Integrable (fun x ↦ effectiveTodaWeight h S α G j x * Real.exp (u j x))
          (TauCeti.riemannianVolume I M)) ∧
        (∀ j, 0 < ∫ x, effectiveTodaWeight h S α G j x * Real.exp (u j x)
          ∂(TauCeti.riemannianVolume I M)) ∧
        (∀ i, ∀ φ : C^∞⟮I, M; ℝ⟯,
          (∫ x, u i x * TauCeti.Manifold.laplaceBeltrami I φ x
              ∂(TauCeti.riemannianVolume I M)) +
            ∑ j : Fin m, K i j * ρ j *
              ((∫ x, effectiveTodaWeight h S α G j x * Real.exp (u j x) * φ x
                  ∂(TauCeti.riemannianVolume I M)) /
                (∫ x, effectiveTodaWeight h S α G j x * Real.exp (u j x)
                  ∂(TauCeti.riemannianVolume I M)) -
                ((TauCeti.riemannianVolume I M).real Set.univ)⁻¹ *
                  ∫ x, φ x ∂(TauCeti.riemannianVolume I M)) = 0)) := rfl

@[simp, grind =] theorem isNormalizedManifoldTodaSol_iff {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (ρ : Fin m → ℝ) (h : Fin m → M → ℝ) (S : Finset M) (α : M → Fin m → ℝ) (G : M → M → ℝ)
    (u : Fin m → M → ℝ) : IsNormalizedManifoldTodaSol I K ρ h S α G u ↔
      0 < (TauCeti.riemannianVolume I M).real Set.univ ∧ (∀ i, Continuous (u i)) ∧
      (∀ i, ∫ x, u i x ∂(TauCeti.riemannianVolume I M) = 0) ∧
      (∀ j, Integrable (fun x ↦ effectiveTodaWeight h S α G j x * Real.exp (u j x))
        (TauCeti.riemannianVolume I M)) ∧
      (∀ j, 0 < ∫ x, effectiveTodaWeight h S α G j x * Real.exp (u j x)
        ∂(TauCeti.riemannianVolume I M)) ∧
      (∀ i, ∀ φ : C^∞⟮I, M; ℝ⟯, (∫ x, u i x * TauCeti.Manifold.laplaceBeltrami I φ x
          ∂(TauCeti.riemannianVolume I M)) +
        ∑ j : Fin m, K i j * ρ j *
          ((∫ x, effectiveTodaWeight h S α G j x * Real.exp (u j x) * φ x
              ∂(TauCeti.riemannianVolume I M)) /
            (∫ x, effectiveTodaWeight h S α G j x * Real.exp (u j x)
              ∂(TauCeti.riemannianVolume I M)) -
            ((TauCeti.riemannianVolume I M).real Set.univ)⁻¹ *
              ∫ x, φ x ∂(TauCeti.riemannianVolume I M)) = 0) := Iff.rfl

end ClosedManifoldToda

/-! ### 4. Canonical Cited External Analytic PDE Statements -/

section ExternalStatements

/-- Exact entire-plane total-mass classification for the single-singularity $\mathrm{SU}(l+1)$
($A_l$) Toda system (Lin–Wei–Ye, *Invent. Math.* 190, 2012). -/
def LinWeiYeEntireMassAStatement : Prop :=
  ∀ {l : ℕ}, 1 ≤ l → ∀ (α : Fin l → ℝ) (u : Fin l → ℂ → ℝ), (∀ i, -1 < α i) →
    IsEntireOriginTodaSol ((AlgebraicGeometry.cartanMatrixA l).map (Int.cast : ℤ → ℝ)) α u →
    ∀ i : Fin l, (2 * Real.pi)⁻¹ * ∫ z : ℂ, Real.exp (u i z) =
      2 * ∑ j : Fin l, ((AlgebraicGeometry.invCartanA l i j : ℚ) : ℝ) *
        ((1 + α j) + (1 + α (Fin.rev j)))

theorem linWeiYeEntireMassAStatement_def : LinWeiYeEntireMassAStatement =
    (∀ {l : ℕ}, 1 ≤ l → ∀ (α : Fin l → ℝ) (u : Fin l → ℂ → ℝ), (∀ i, -1 < α i) →
      IsEntireOriginTodaSol ((AlgebraicGeometry.cartanMatrixA l).map (Int.cast : ℤ → ℝ)) α u →
      ∀ i : Fin l, (2 * Real.pi)⁻¹ * ∫ z : ℂ, Real.exp (u i z) =
        2 * ∑ j : Fin l, ((AlgebraicGeometry.invCartanA l i j : ℚ) : ℝ) *
          ((1 + α j) + (1 + α (Fin.rev j)))) := rfl

@[simp, grind =] theorem linWeiYeEntireMassAStatement_iff : LinWeiYeEntireMassAStatement ↔
    ∀ {l : ℕ}, 1 ≤ l → ∀ (α : Fin l → ℝ) (u : Fin l → ℂ → ℝ), (∀ i, -1 < α i) →
      IsEntireOriginTodaSol ((AlgebraicGeometry.cartanMatrixA l).map (Int.cast : ℤ → ℝ)) α u →
      ∀ i : Fin l, (2 * Real.pi)⁻¹ * ∫ z : ℂ, Real.exp (u i z) =
        2 * ∑ j : Fin l, ((AlgebraicGeometry.invCartanA l i j : ℚ) : ℝ) *
          ((1 + α j) + (1 + α (Fin.rev j))) := Iff.rfl

/-- Multi-singularity entire-plane mass quantization for the $A_l$ Toda system
(Lin–Yang–Zhong, *J. Differ. Geom.* 114, 2020). -/
def LinYangZhongEntireMassAStatement : Prop :=
  ∀ {l N : ℕ}, 1 ≤ l → ∀ (pts : Fin (N + 1) → ℂ) (α : Fin (N + 1) → Fin l → ℝ)
    (u : Fin l → ℂ → ℝ), Function.Injective pts → pts 0 = 0 → (∀ i, -1 < α 0 i) →
    (∀ (r : Fin N) (i : Fin l), ∃ k : ℕ, α r.succ i = (k : ℝ)) →
    IsEntireSingularTodaSol ((AlgebraicGeometry.cartanMatrixA l).map (Int.cast : ℤ → ℝ)) pts α u →
    ∃ (f : Equiv.Perm (Fin (l + 1))) (M : Fin l → ℤ), ∀ i : Fin l,
      (2 * Real.pi)⁻¹ * ∫ z : ℂ, Real.exp (u i z) =
        2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (l + 1) ↦ j.val < i.val + 1),
          ((∑ r ∈ Finset.univ.filter (fun r : Fin l ↦ r.val < (f j).val), (1 + α 0 r)) -
            (∑ r ∈ Finset.univ.filter (fun r : Fin l ↦ r.val < j.val), (1 + α 0 r))) +
          2 * (M i : ℝ)

theorem linYangZhongEntireMassAStatement_def : LinYangZhongEntireMassAStatement =
    (∀ {l N : ℕ}, 1 ≤ l → ∀ (pts : Fin (N + 1) → ℂ) (α : Fin (N + 1) → Fin l → ℝ)
      (u : Fin l → ℂ → ℝ), Function.Injective pts → pts 0 = 0 → (∀ i, -1 < α 0 i) →
      (∀ (r : Fin N) (i : Fin l), ∃ k : ℕ, α r.succ i = (k : ℝ)) →
      IsEntireSingularTodaSol ((AlgebraicGeometry.cartanMatrixA l).map (Int.cast : ℤ → ℝ)) pts α u →
      ∃ (f : Equiv.Perm (Fin (l + 1))) (M : Fin l → ℤ), ∀ i : Fin l,
        (2 * Real.pi)⁻¹ * ∫ z : ℂ, Real.exp (u i z) =
          2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (l + 1) ↦ j.val < i.val + 1),
            ((∑ r ∈ Finset.univ.filter (fun r : Fin l ↦ r.val < (f j).val), (1 + α 0 r)) -
              (∑ r ∈ Finset.univ.filter (fun r : Fin l ↦ r.val < j.val), (1 + α 0 r))) +
            2 * (M i : ℝ)) := rfl

@[simp, grind =] theorem linYangZhongEntireMassAStatement_iff : LinYangZhongEntireMassAStatement ↔
    ∀ {l N : ℕ}, 1 ≤ l → ∀ (pts : Fin (N + 1) → ℂ) (α : Fin (N + 1) → Fin l → ℝ)
      (u : Fin l → ℂ → ℝ), Function.Injective pts → pts 0 = 0 → (∀ i, -1 < α 0 i) →
      (∀ (r : Fin N) (i : Fin l), ∃ k : ℕ, α r.succ i = (k : ℝ)) →
      IsEntireSingularTodaSol ((AlgebraicGeometry.cartanMatrixA l).map (Int.cast : ℤ → ℝ)) pts α u →
      ∃ (f : Equiv.Perm (Fin (l + 1))) (M : Fin l → ℤ), ∀ i : Fin l,
        (2 * Real.pi)⁻¹ * ∫ z : ℂ, Real.exp (u i z) =
          2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (l + 1) ↦ j.val < i.val + 1),
            ((∑ r ∈ Finset.univ.filter (fun r : Fin l ↦ r.val < (f j).val), (1 + α 0 r)) -
              (∑ r ∈ Finset.univ.filter (fun r : Fin l ↦ r.val < j.val), (1 + α 0 r))) +
            2 * (M i : ℝ) := Iff.rfl

/-- Multi-singularity entire-plane mass quantization for the $C_{l+1}$ Toda system
(Lin–Yang–Zhong, *J. Differ. Geom.* 114, 2020). -/
def LinYangZhongEntireMassCStatement : Prop :=
  ∀ {l N : ℕ}, 1 ≤ l → ∀ (pts : Fin (N + 1) → ℂ) (α : Fin (N + 1) → Fin (l + 1) → ℝ)
    (u : Fin (l + 1) → ℂ → ℝ), Function.Injective pts → pts 0 = 0 → (∀ i, -1 < α 0 i) →
    (∀ (r : Fin N) (i : Fin (l + 1)), ∃ k : ℕ, α r.succ i = (k : ℝ)) →
    IsEntireSingularTodaSol ((CartanMatrix.C (l + 1)).map (Int.cast : ℤ → ℝ)) pts α u →
    ∃ (f : Equiv.Perm (Fin (2 * l + 2))) (M : Fin (l + 1) → ℤ),
      (∀ j : Fin (2 * l + 2), f (Fin.rev j) = Fin.rev (f j)) ∧
      let αBar (r : Fin (2 * l + 1)) : ℝ :=
        if h : r.val < l + 1 then α 0 ⟨r.val, h⟩ else α 0 ⟨2 * l - r.val, by omega⟩
      ∀ i : Fin (l + 1), (2 * Real.pi)⁻¹ * ∫ z : ℂ, Real.exp (u i z) =
        2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * l + 2) ↦ j.val < i.val + 1),
          ((∑ r ∈ Finset.univ.filter (fun r : Fin (2 * l + 1) ↦ r.val < (f j).val), (1 + αBar r)) -
            (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * l + 1) ↦ r.val < j.val), (1 + αBar r))) +
          2 * (M i : ℝ)

theorem linYangZhongEntireMassCStatement_def : LinYangZhongEntireMassCStatement =
    (∀ {l N : ℕ}, 1 ≤ l → ∀ (pts : Fin (N + 1) → ℂ) (α : Fin (N + 1) → Fin (l + 1) → ℝ)
      (u : Fin (l + 1) → ℂ → ℝ), Function.Injective pts → pts 0 = 0 → (∀ i, -1 < α 0 i) →
      (∀ (r : Fin N) (i : Fin (l + 1)), ∃ k : ℕ, α r.succ i = (k : ℝ)) →
      IsEntireSingularTodaSol ((CartanMatrix.C (l + 1)).map (Int.cast : ℤ → ℝ)) pts α u →
      ∃ (f : Equiv.Perm (Fin (2 * l + 2))) (M : Fin (l + 1) → ℤ),
        (∀ j : Fin (2 * l + 2), f (Fin.rev j) = Fin.rev (f j)) ∧
        let αBar (r : Fin (2 * l + 1)) : ℝ :=
          if h : r.val < l + 1 then α 0 ⟨r.val, h⟩ else α 0 ⟨2 * l - r.val, by omega⟩
        ∀ i : Fin (l + 1), (2 * Real.pi)⁻¹ * ∫ z : ℂ, Real.exp (u i z) =
          2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * l + 2) ↦ j.val < i.val + 1),
            ((∑ r ∈ Finset.univ.filter (fun r : Fin (2 * l + 1) ↦ r.val < (f j).val),
                (1 + αBar r)) -
              (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * l + 1) ↦ r.val < j.val), (1 + αBar r))) +
            2 * (M i : ℝ)) := rfl

@[simp, grind =] theorem linYangZhongEntireMassCStatement_iff : LinYangZhongEntireMassCStatement ↔
    ∀ {l N : ℕ}, 1 ≤ l → ∀ (pts : Fin (N + 1) → ℂ) (α : Fin (N + 1) → Fin (l + 1) → ℝ)
      (u : Fin (l + 1) → ℂ → ℝ), Function.Injective pts → pts 0 = 0 → (∀ i, -1 < α 0 i) →
      (∀ (r : Fin N) (i : Fin (l + 1)), ∃ k : ℕ, α r.succ i = (k : ℝ)) →
      IsEntireSingularTodaSol ((CartanMatrix.C (l + 1)).map (Int.cast : ℤ → ℝ)) pts α u →
      ∃ (f : Equiv.Perm (Fin (2 * l + 2))) (M : Fin (l + 1) → ℤ),
        (∀ j : Fin (2 * l + 2), f (Fin.rev j) = Fin.rev (f j)) ∧
        let αBar (r : Fin (2 * l + 1)) : ℝ :=
          if h : r.val < l + 1 then α 0 ⟨r.val, h⟩ else α 0 ⟨2 * l - r.val, by omega⟩
        ∀ i : Fin (l + 1), (2 * Real.pi)⁻¹ * ∫ z : ℂ, Real.exp (u i z) =
          2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * l + 2) ↦ j.val < i.val + 1),
            ((∑ r ∈ Finset.univ.filter (fun r : Fin (2 * l + 1) ↦ r.val < (f j).val),
                (1 + αBar r)) -
              (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * l + 1) ↦ r.val < j.val), (1 + αBar r))) +
            2 * (M i : ℝ) := Iff.rfl

/-- One elementary bubble-tree scaling step from local mass vector `σ` to `σ'` for a Toda
system with matrix `K : Matrix (Fin m) (Fin m) ℝ` and origin weights `α : Fin m → ℝ`. -/
def IsTodaScalingStep {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (α σ σ' : Fin m → ℝ) : Prop :=
  (∃ n : Fin m → ℤ, ∀ i, σ' i = σ i + 2 * (n i : ℝ)) ∨
  ∃ (r N : ℕ) (e : Fin r → Fin m), 0 < r ∧ r < m ∧ Function.Injective e ∧
    ∃ (pts : Fin (N + 1) → ℂ) (β : Fin (N + 1) → Fin r → ℝ) (v : Fin r → ℂ → ℝ),
      Function.Injective pts ∧ pts 0 = 0 ∧
      (∀ a : Fin r, β 0 a = α (e a) - (1 / 2 : ℝ) * ∑ j : Fin m, K (e a) j * σ j) ∧
      (∀ a : Fin r, -1 < β 0 a) ∧ (∀ (q : Fin N) (a : Fin r), ∃ k : ℕ, β q.succ a = (k : ℝ)) ∧
      IsEntireSingularTodaSol (K.submatrix e e) pts β v ∧
      (∀ a : Fin r, σ' (e a) = σ (e a) + (2 * Real.pi)⁻¹ * ∫ z : ℂ, Real.exp (v a z)) ∧
      (∀ i : Fin m, i ∉ Set.range e → σ' i = σ i)

theorem isTodaScalingStep_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (α σ σ' : Fin m → ℝ) :
    IsTodaScalingStep K α σ σ' = ((∃ n : Fin m → ℤ, ∀ i, σ' i = σ i + 2 * (n i : ℝ)) ∨
      ∃ (r N : ℕ) (e : Fin r → Fin m), 0 < r ∧ r < m ∧ Function.Injective e ∧
        ∃ (pts : Fin (N + 1) → ℂ) (β : Fin (N + 1) → Fin r → ℝ) (v : Fin r → ℂ → ℝ),
          Function.Injective pts ∧ pts 0 = 0 ∧
          (∀ a : Fin r, β 0 a = α (e a) - (1 / 2 : ℝ) * ∑ j : Fin m, K (e a) j * σ j) ∧
          (∀ a : Fin r, -1 < β 0 a) ∧ (∀ (q : Fin N) (a : Fin r), ∃ k : ℕ, β q.succ a = (k : ℝ)) ∧
          IsEntireSingularTodaSol (K.submatrix e e) pts β v ∧
          (∀ a : Fin r, σ' (e a) = σ (e a) + (2 * Real.pi)⁻¹ * ∫ z : ℂ, Real.exp (v a z)) ∧
          (∀ i : Fin m, i ∉ Set.range e → σ' i = σ i)) := rfl

@[simp, grind =] theorem isTodaScalingStep_iff {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (α σ σ' : Fin m → ℝ) : IsTodaScalingStep K α σ σ' ↔
      (∃ n : Fin m → ℤ, ∀ i, σ' i = σ i + 2 * (n i : ℝ)) ∨
      ∃ (r N : ℕ) (e : Fin r → Fin m), 0 < r ∧ r < m ∧ Function.Injective e ∧
        ∃ (pts : Fin (N + 1) → ℂ) (β : Fin (N + 1) → Fin r → ℝ) (v : Fin r → ℂ → ℝ),
          Function.Injective pts ∧ pts 0 = 0 ∧
          (∀ a : Fin r, β 0 a = α (e a) - (1 / 2 : ℝ) * ∑ j : Fin m, K (e a) j * σ j) ∧
          (∀ a : Fin r, -1 < β 0 a) ∧ (∀ (q : Fin N) (a : Fin r), ∃ k : ℕ, β q.succ a = (k : ℝ)) ∧
          IsEntireSingularTodaSol (K.submatrix e e) pts β v ∧
          (∀ a : Fin r, σ' (e a) = σ (e a) + (2 * Real.pi)⁻¹ * ∫ z : ℂ, Real.exp (v a z)) ∧
          (∀ i : Fin m, i ∉ Set.range e → σ' i = σ i) := Iff.rfl

/-- Finite-step bubble-tree scaling decomposition for constrained planar singular Toda blow-up
sequences (Cui–Wei–Yang–Zhang, 2022; Lin–Yang–Zhong, 2020). -/
def PlanarTodaBubbleTreeStatement {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℝ) : Prop :=
  ∀ (α : Fin m → ℝ) (u : ℕ → Fin m → ℂ → ℝ) (σ : Fin m → ℝ) (C : ℝ),
    (∀ i, -1 < α i) → (∑ i : Fin m, w i * α i = 0) →
    (∀ k, IsOriginSingularTodaSolOn K ⟨Metric.ball 0 1, isOpen_ball⟩ α (u k)) →
    (∀ k, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ∑ i : Fin m, w i * u k i z = C) →
    IsIsolatedOriginBlowUp α u → HasLocalMassAt u σ →
    Relation.ReflTransGen (IsTodaScalingStep K α) 0 σ

theorem planarTodaBubbleTreeStatement_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℝ) :
    PlanarTodaBubbleTreeStatement K w =
      (∀ (α : Fin m → ℝ) (u : ℕ → Fin m → ℂ → ℝ) (σ : Fin m → ℝ) (C : ℝ),
        (∀ i, -1 < α i) → (∑ i : Fin m, w i * α i = 0) →
        (∀ k, IsOriginSingularTodaSolOn K ⟨Metric.ball 0 1, isOpen_ball⟩ α (u k)) →
        (∀ k, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ∑ i : Fin m, w i * u k i z = C) →
        IsIsolatedOriginBlowUp α u → HasLocalMassAt u σ →
        Relation.ReflTransGen (IsTodaScalingStep K α) 0 σ) := rfl

@[simp, grind =] theorem planarTodaBubbleTreeStatement_iff {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin m → ℝ) : PlanarTodaBubbleTreeStatement K w ↔
      ∀ (α : Fin m → ℝ) (u : ℕ → Fin m → ℂ → ℝ) (σ : Fin m → ℝ) (C : ℝ),
        (∀ i, -1 < α i) → (∑ i : Fin m, w i * α i = 0) →
        (∀ k, IsOriginSingularTodaSolOn K ⟨Metric.ball 0 1, isOpen_ball⟩ α (u k)) →
        (∀ k, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ∑ i : Fin m, w i * u k i z = C) →
        IsIsolatedOriginBlowUp α u → HasLocalMassAt u σ →
        Relation.ReflTransGen (IsTodaScalingStep K α) 0 σ := Iff.rfl

/-- Rescaled bubbling behavior around `xk` and `lk` for `u ∘ φ`: component maximum `M_k → +∞`
attained at `xk` over `B(xk k, lk k)`, `l_k / ε_k → +∞`, `C^2_loc` convergence on a nonempty proper
subset `Set.range e` to an entire regular subsystem solution, and divergence to `-∞` outside
`Set.range e`. -/
def IsBubblingRescaledAt {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (u : ℕ → Fin m → ℂ → ℝ)
    (φ : ℕ → ℕ) (xk : ℕ → ℂ) (lk : ℕ → ℝ) : Prop :=
  ∃ M : ℕ → ℝ,
    (∀ k, (∀ i, ∀ z ∈ Metric.ball (xk k) (lk k), u (φ k) i z ≤ M k) ∧
      (∃ i, u (φ k) i (xk k) = M k)) ∧
    Filter.Tendsto M Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun k ↦ lk k / Real.exp (-(1 / 2 : ℝ) * M k)) Filter.atTop Filter.atTop ∧
    ∃ (r : ℕ) (e : Fin r → Fin m) (v : Fin r → ℂ → ℝ), 0 < r ∧ r < m ∧ Function.Injective e ∧
      IsEntireSingularTodaSol (K.submatrix e e) (Fin.elim0 : Fin 0 → ℂ) Fin.elim0 v ∧
      (∀ (a : Fin r) (Kset : Set ℂ), IsCompact Kset → ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀, ∀ y ∈ Kset,
        let εk := Real.exp (-(1 / 2 : ℝ) * M k)
        let vk (z : ℂ) := u (φ k) (e a) (xk k + (εk : ℂ) * z) + 2 * Real.log εk
        |vk y - v a y| ≤ ε ∧ ‖fderiv ℝ vk y - fderiv ℝ (v a) y‖ ≤ ε ∧
          ‖fderiv ℝ (fderiv ℝ vk) y - fderiv ℝ (fderiv ℝ (v a)) y‖ ≤ ε) ∧
      (∀ (s : Fin m), s ∉ Set.range e → ∀ (Kset : Set ℂ), IsCompact Kset →
        ∀ B : ℝ, ∃ K₀, ∀ k ≥ K₀, ∀ y ∈ Kset,
          let εk := Real.exp (-(1 / 2 : ℝ) * M k)
          u (φ k) s (xk k + (εk : ℂ) * y) + 2 * Real.log εk ≤ B)

theorem isBubblingRescaledAt_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (u : ℕ → Fin m → ℂ → ℝ)
    (φ : ℕ → ℕ) (xk : ℕ → ℂ) (lk : ℕ → ℝ) :
    IsBubblingRescaledAt K u φ xk lk =
      (∃ M : ℕ → ℝ,
        (∀ k, (∀ i, ∀ z ∈ Metric.ball (xk k) (lk k), u (φ k) i z ≤ M k) ∧
          (∃ i, u (φ k) i (xk k) = M k)) ∧
        Filter.Tendsto M Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun k ↦ lk k / Real.exp (-(1 / 2 : ℝ) * M k)) Filter.atTop Filter.atTop ∧
        ∃ (r : ℕ) (e : Fin r → Fin m) (v : Fin r → ℂ → ℝ), 0 < r ∧ r < m ∧ Function.Injective e ∧
          IsEntireSingularTodaSol (K.submatrix e e) (Fin.elim0 : Fin 0 → ℂ) Fin.elim0 v ∧
          (∀ (a : Fin r) (Kset : Set ℂ), IsCompact Kset → ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀, ∀ y ∈ Kset,
            let εk := Real.exp (-(1 / 2 : ℝ) * M k)
            let vk (z : ℂ) := u (φ k) (e a) (xk k + (εk : ℂ) * z) + 2 * Real.log εk
            |vk y - v a y| ≤ ε ∧ ‖fderiv ℝ vk y - fderiv ℝ (v a) y‖ ≤ ε ∧
              ‖fderiv ℝ (fderiv ℝ vk) y - fderiv ℝ (fderiv ℝ (v a)) y‖ ≤ ε) ∧
          (∀ (s : Fin m), s ∉ Set.range e → ∀ (Kset : Set ℂ), IsCompact Kset →
            ∀ B : ℝ, ∃ K₀, ∀ k ≥ K₀, ∀ y ∈ Kset,
              let εk := Real.exp (-(1 / 2 : ℝ) * M k)
              u (φ k) s (xk k + (εk : ℂ) * y) + 2 * Real.log εk ≤ B)) := rfl

@[simp, grind =] theorem isBubblingRescaledAt_iff {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (u : ℕ → Fin m → ℂ → ℝ) (φ : ℕ → ℕ) (xk : ℕ → ℂ) (lk : ℕ → ℝ) :
    IsBubblingRescaledAt K u φ xk lk ↔
      ∃ M : ℕ → ℝ,
        (∀ k, (∀ i, ∀ z ∈ Metric.ball (xk k) (lk k), u (φ k) i z ≤ M k) ∧
          (∃ i, u (φ k) i (xk k) = M k)) ∧
        Filter.Tendsto M Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun k ↦ lk k / Real.exp (-(1 / 2 : ℝ) * M k)) Filter.atTop Filter.atTop ∧
        ∃ (r : ℕ) (e : Fin r → Fin m) (v : Fin r → ℂ → ℝ), 0 < r ∧ r < m ∧ Function.Injective e ∧
          IsEntireSingularTodaSol (K.submatrix e e) (Fin.elim0 : Fin 0 → ℂ) Fin.elim0 v ∧
          (∀ (a : Fin r) (Kset : Set ℂ), IsCompact Kset → ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀, ∀ y ∈ Kset,
            let εk := Real.exp (-(1 / 2 : ℝ) * M k)
            let vk (z : ℂ) := u (φ k) (e a) (xk k + (εk : ℂ) * z) + 2 * Real.log εk
            |vk y - v a y| ≤ ε ∧ ‖fderiv ℝ vk y - fderiv ℝ (v a) y‖ ≤ ε ∧
              ‖fderiv ℝ (fderiv ℝ vk) y - fderiv ℝ (fderiv ℝ (v a)) y‖ ≤ ε) ∧
          (∀ (s : Fin m), s ∉ Set.range e → ∀ (Kset : Set ℂ), IsCompact Kset →
            ∀ B : ℝ, ∃ K₀, ∀ k ≥ K₀, ∀ y ∈ Kset,
              let εk := Real.exp (-(1 / 2 : ℝ) * M k)
              u (φ k) s (xk k + (εk : ℂ) * y) + 2 * Real.log εk ≤ B) := Iff.rfl

/-- The standard bubbling-disk selection process for constrained planar singular Toda systems
(Cui–Wei–Yang–Zhang, 2022; Lin–Yang–Zhong, 2020). -/
def PlanarTodaSelectionStatement {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℝ) : Prop :=
  ∀ (α : Fin m → ℝ) (u : ℕ → Fin m → ℂ → ℝ) (C : ℝ), (∀ i, -1 < α i) →
    (∑ i : Fin m, w i * α i = 0) →
    (∀ k, IsOriginSingularTodaSolOn K ⟨Metric.ball 0 1, isOpen_ball⟩ α (u k)) →
    (∀ k, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ∑ i : Fin m, w i * u k i z = C) →
    IsIsolatedOriginBlowUp α u →
    ∃ (φ : ℕ → ℕ) (q : ℕ) (x : ℕ → Fin q → ℂ) (l : ℕ → Fin q → ℝ) (C₀ : ℝ),
      StrictMono φ ∧ (∀ k j, 0 < l k j) ∧ (∀ k j, x k j ≠ 0) ∧ (∀ k, Function.Injective (x k)) ∧
      let badSet (k : ℕ) : Set ℂ := insert (0 : ℂ) (Set.range (x k))
      (∀ k i, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ badSet k,
        u (φ k) i z + 2 * Real.log (Metric.infDist z (badSet k)) ≤ C₀) ∧
      (∀ j, Filter.Tendsto (fun k ↦ x k j) Filter.atTop (nhds 0)) ∧
      (∀ j, Filter.Tendsto (fun k ↦ l k j) Filter.atTop (nhds 0)) ∧
      (∀ k j, l k j ≤ (1 / 2 : ℝ) * Metric.infDist (x k j) (badSet k \ {x k j})) ∧
      (∀ k j₁ j₂, j₁ ≠ j₂ →
        Disjoint (Metric.ball (x k j₁) (l k j₁)) (Metric.ball (x k j₂) (l k j₂))) ∧
      (∀ j : Fin q, IsBubblingRescaledAt K u φ (fun k ↦ x k j) (fun k ↦ l k j))

theorem planarTodaSelectionStatement_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℝ) :
    PlanarTodaSelectionStatement K w =
      (∀ (α : Fin m → ℝ) (u : ℕ → Fin m → ℂ → ℝ) (C : ℝ), (∀ i, -1 < α i) →
        (∑ i : Fin m, w i * α i = 0) →
        (∀ k, IsOriginSingularTodaSolOn K ⟨Metric.ball 0 1, isOpen_ball⟩ α (u k)) →
        (∀ k, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ∑ i : Fin m, w i * u k i z = C) →
        IsIsolatedOriginBlowUp α u →
        ∃ (φ : ℕ → ℕ) (q : ℕ) (x : ℕ → Fin q → ℂ) (l : ℕ → Fin q → ℝ) (C₀ : ℝ),
          StrictMono φ ∧ (∀ k j, 0 < l k j) ∧ (∀ k j, x k j ≠ 0) ∧ (∀ k, Function.Injective (x k)) ∧
          let badSet (k : ℕ) : Set ℂ := insert (0 : ℂ) (Set.range (x k))
          (∀ k i, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ badSet k,
            u (φ k) i z + 2 * Real.log (Metric.infDist z (badSet k)) ≤ C₀) ∧
          (∀ j, Filter.Tendsto (fun k ↦ x k j) Filter.atTop (nhds 0)) ∧
          (∀ j, Filter.Tendsto (fun k ↦ l k j) Filter.atTop (nhds 0)) ∧
          (∀ k j, l k j ≤ (1 / 2 : ℝ) * Metric.infDist (x k j) (badSet k \ {x k j})) ∧
          (∀ k j₁ j₂, j₁ ≠ j₂ →
            Disjoint (Metric.ball (x k j₁) (l k j₁)) (Metric.ball (x k j₂) (l k j₂))) ∧
          (∀ j : Fin q, IsBubblingRescaledAt K u φ (fun k ↦ x k j) (fun k ↦ l k j))) := rfl

@[simp, grind =] theorem planarTodaSelectionStatement_iff {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin m → ℝ) : PlanarTodaSelectionStatement K w ↔
      ∀ (α : Fin m → ℝ) (u : ℕ → Fin m → ℂ → ℝ) (C : ℝ), (∀ i, -1 < α i) →
        (∑ i : Fin m, w i * α i = 0) →
        (∀ k, IsOriginSingularTodaSolOn K ⟨Metric.ball 0 1, isOpen_ball⟩ α (u k)) →
        (∀ k, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ∑ i : Fin m, w i * u k i z = C) →
        IsIsolatedOriginBlowUp α u →
        ∃ (φ : ℕ → ℕ) (q : ℕ) (x : ℕ → Fin q → ℂ) (l : ℕ → Fin q → ℝ) (C₀ : ℝ),
          StrictMono φ ∧ (∀ k j, 0 < l k j) ∧ (∀ k j, x k j ≠ 0) ∧ (∀ k, Function.Injective (x k)) ∧
          let badSet (k : ℕ) : Set ℂ := insert (0 : ℂ) (Set.range (x k))
          (∀ k i, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ badSet k,
            u (φ k) i z + 2 * Real.log (Metric.infDist z (badSet k)) ≤ C₀) ∧
          (∀ j, Filter.Tendsto (fun k ↦ x k j) Filter.atTop (nhds 0)) ∧
          (∀ j, Filter.Tendsto (fun k ↦ l k j) Filter.atTop (nhds 0)) ∧
          (∀ k j, l k j ≤ (1 / 2 : ℝ) * Metric.infDist (x k j) (badSet k \ {x k j})) ∧
          (∀ k j₁ j₂, j₁ ≠ j₂ →
            Disjoint (Metric.ball (x k j₁) (l k j₁)) (Metric.ball (x k j₂) (l k j₂))) ∧
          (∀ j : Fin q,
            IsBubblingRescaledAt K u φ (fun k ↦ x k j) (fun k ↦ l k j)) := Iff.rfl

/-- Green's formula + singular-logarithm + Harnack boundary oscillation decomposition for
constrained origin-singular planar Toda blow-up sequences away from their bubbling bad sets
`badSet k` (Lin–Wei–Zhang, 2015; Liu–Wang, 2021). The bad sets `badSet k` must be nonempty
and finite (containing `0` whenever `∃ i, α i ≠ 0`) and satisfy the Harnack upper bound
`u k i z + 2 * log dist(z, badSet k) ≤ C₀`. -/
def PlanarTodaGreenRepresentationStatement {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin m → ℝ) : Prop :=
  ∀ (α : Fin m → ℝ) (u : ℕ → Fin m → ℂ → ℝ) (C : ℝ), (∀ i, -1 < α i) →
    (∑ i : Fin m, w i * α i = 0) →
    (∀ k, IsOriginSingularTodaSolOn K ⟨Metric.ball 0 1, isOpen_ball⟩ α (u k)) →
    (∀ k, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ∑ i : Fin m, w i * u k i z = C) →
    IsIsolatedOriginBlowUp α u →
    ∀ (badSet : ℕ → Set ℂ), (∀ k, (badSet k).Nonempty) → (∀ k, (badSet k).Finite) →
      (∀ k, (∃ i, α i ≠ 0) → (0 : ℂ) ∈ badSet k) →
      (∃ C₀ : ℝ, ∀ k i, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ badSet k,
        u k i z + 2 * Real.log (Metric.infDist z (badSet k)) ≤ C₀) →
      ∃ (f h : ℕ → Fin m → ℂ → ℝ) (M L B : ℝ),
        (∀ k i, IntegrableOn (f k i) (Metric.ball (0 : ℂ) 1)) ∧
        (∀ k i, ∫ y in Metric.ball (0 : ℂ) 1, |f k i y| ≤ M) ∧
        (∀ k i, ∀ y ∈ Metric.ball (0 : ℂ) 1 \ badSet k,
          |f k i y| ≤ L / Metric.infDist y (badSet k) ^ 2) ∧
        (∀ k i, InnerProductSpace.HarmonicContOnCl (h k i) (Metric.ball (0 : ℂ) 1)) ∧
        (∀ k i, ∀ x ∈ Metric.sphere (0 : ℂ) 1, ∀ y ∈ Metric.sphere (0 : ℂ) 1,
          |h k i x - h k i y| ≤ B) ∧
        (∀ k i, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ badSet k,
          u k i z =
            (∫ y in Metric.ball (0 : ℂ) 1, TauCeti.planarGreenKernel z y * f k i y) +
              h k i z + 2 * α i * Real.log ‖z‖)

theorem planarTodaGreenRepresentationStatement_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin m → ℝ) : PlanarTodaGreenRepresentationStatement K w =
      (∀ (α : Fin m → ℝ) (u : ℕ → Fin m → ℂ → ℝ) (C : ℝ), (∀ i, -1 < α i) →
        (∑ i : Fin m, w i * α i = 0) →
        (∀ k, IsOriginSingularTodaSolOn K ⟨Metric.ball 0 1, isOpen_ball⟩ α (u k)) →
        (∀ k, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ∑ i : Fin m, w i * u k i z = C) →
        IsIsolatedOriginBlowUp α u →
        ∀ (badSet : ℕ → Set ℂ), (∀ k, (badSet k).Nonempty) → (∀ k, (badSet k).Finite) →
          (∀ k, (∃ i, α i ≠ 0) → (0 : ℂ) ∈ badSet k) →
          (∃ C₀ : ℝ, ∀ k i, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ badSet k,
            u k i z + 2 * Real.log (Metric.infDist z (badSet k)) ≤ C₀) →
          ∃ (f h : ℕ → Fin m → ℂ → ℝ) (M L B : ℝ),
            (∀ k i, IntegrableOn (f k i) (Metric.ball (0 : ℂ) 1)) ∧
            (∀ k i, ∫ y in Metric.ball (0 : ℂ) 1, |f k i y| ≤ M) ∧
            (∀ k i, ∀ y ∈ Metric.ball (0 : ℂ) 1 \ badSet k,
              |f k i y| ≤ L / Metric.infDist y (badSet k) ^ 2) ∧
            (∀ k i, InnerProductSpace.HarmonicContOnCl (h k i) (Metric.ball (0 : ℂ) 1)) ∧
            (∀ k i, ∀ x ∈ Metric.sphere (0 : ℂ) 1, ∀ y ∈ Metric.sphere (0 : ℂ) 1,
              |h k i x - h k i y| ≤ B) ∧
            (∀ k i, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ badSet k,
              u k i z =
                (∫ y in Metric.ball (0 : ℂ) 1, TauCeti.planarGreenKernel z y * f k i y) +
                  h k i z + 2 * α i * Real.log ‖z‖)) := rfl

@[simp, grind =] theorem planarTodaGreenRepresentationStatement_iff {m : ℕ}
    (K : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℝ) :
    PlanarTodaGreenRepresentationStatement K w ↔
      ∀ (α : Fin m → ℝ) (u : ℕ → Fin m → ℂ → ℝ) (C : ℝ), (∀ i, -1 < α i) →
        (∑ i : Fin m, w i * α i = 0) →
        (∀ k, IsOriginSingularTodaSolOn K ⟨Metric.ball 0 1, isOpen_ball⟩ α (u k)) →
        (∀ k, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ∑ i : Fin m, w i * u k i z = C) →
        IsIsolatedOriginBlowUp α u →
        ∀ (badSet : ℕ → Set ℂ), (∀ k, (badSet k).Nonempty) → (∀ k, (badSet k).Finite) →
          (∀ k, (∃ i, α i ≠ 0) → (0 : ℂ) ∈ badSet k) →
          (∃ C₀ : ℝ, ∀ k i, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ badSet k,
            u k i z + 2 * Real.log (Metric.infDist z (badSet k)) ≤ C₀) →
          ∃ (f h : ℕ → Fin m → ℂ → ℝ) (M L B : ℝ),
            (∀ k i, IntegrableOn (f k i) (Metric.ball (0 : ℂ) 1)) ∧
            (∀ k i, ∫ y in Metric.ball (0 : ℂ) 1, |f k i y| ≤ M) ∧
            (∀ k i, ∀ y ∈ Metric.ball (0 : ℂ) 1 \ badSet k,
              |f k i y| ≤ L / Metric.infDist y (badSet k) ^ 2) ∧
            (∀ k i, InnerProductSpace.HarmonicContOnCl (h k i) (Metric.ball (0 : ℂ) 1)) ∧
            (∀ k i, ∀ x ∈ Metric.sphere (0 : ℂ) 1, ∀ y ∈ Metric.sphere (0 : ℂ) 1,
              |h k i x - h k i y| ≤ B) ∧
            (∀ k i, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ badSet k,
              u k i z =
                (∫ y in Metric.ball (0 : ℂ) 1, TauCeti.planarGreenKernel z y * f k i y) +
                  h k i z + 2 * α i * Real.log ‖z‖) := Iff.rfl

/-- Radial inner/outer gradient expansion on a geometrically separated annulus around `0` under
fast decay on `∂B(x_k, r_k)` (Lin–Zhang, 2010; Cui–Wei–Yang–Zhang, 2022): `badSet k` is a finite
Harnack bad-point set (`u k i z + 2 * log dist(z, badSet k) ≤ C₀`), `0 ∈ badSet' k ⊆ badSet k`,
and after translating `x_k` to `0` (`WLOG x_k = 0`) and choosing intermediate radii `θ_k`, the
solutions preserve local masses and satisfy inner/outer radial gradient asymptotics. -/
def PlanarTodaGradientAsympStatement {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin m → ℝ) : Prop :=
  ∀ (α σ : Fin m → ℝ) (u : ℕ → Fin m → ℂ → ℝ) (C : ℝ) (badSet badSet' : ℕ → Set ℂ)
    (xk : ℕ → ℂ) (rk : ℕ → ℝ),
    (∀ i, -1 < α i) → (∑ i : Fin m, w i * α i = 0) →
    (∀ k, IsOriginSingularTodaSolOn K ⟨Metric.ball 0 1, isOpen_ball⟩ α (u k)) →
    (∀ k, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ∑ i : Fin m, w i * u k i z = C) →
    IsIsolatedOriginBlowUp α u →
    (∀ k, (badSet k).Finite) →
    (∃ C₀ : ℝ, ∀ k i, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ badSet k,
      u k i z + 2 * Real.log (Metric.infDist z (badSet k)) ≤ C₀) →
    (∀ k, badSet' k ⊆ badSet k ∧ (0 : ℂ) ∈ badSet' k ∧
      badSet' k ⊆ Metric.ball (xk k) (rk k) ∧ Metric.ball (xk k) (rk k) ⊆ Metric.ball 0 1) →
    (∀ k, 0 < rk k) →
    (∀ δ > 0, ∀ᶠ k in Filter.atTop,
      ∀ z₁ ∈ badSet' k, ∀ z₂ ∈ badSet k \ badSet' k,
        Metric.infDist z₁ (Metric.sphere (xk k) (rk k)) ≤
          δ * Metric.infDist z₂ (Metric.sphere (xk k) (rk k))) →
    (∀ i, HasFastDecayOn (fun k z ↦ u k i z) xk rk) →
    (∀ i, Filter.Tendsto (fun k ↦ diskMass (rk k) (xk k) (u k i))
      Filter.atTop (nhds (σ i))) →
    ∃ (u' : ℕ → Fin m → ℂ → ℝ) (C' θ : ℕ → ℝ),
      (∀ k, IsOriginSingularTodaSolOn K ⟨Metric.ball 0 1, isOpen_ball⟩ α (u' k)) ∧
      (∀ k, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ∑ i : Fin m, w i * u' k i z = C' k) ∧
      (∀ᶠ k in Filter.atTop, 0 < θ k) ∧ (∀ᶠ k in Filter.atTop, θ k < 1) ∧
      (∀ i, HasFastDecayOn (fun k z ↦ u' k i z) (fun _ ↦ 0) θ) ∧
      (∀ i, Filter.Tendsto (fun k ↦ diskMass (θ k) 0 (u' k i)) Filter.atTop (nhds (σ i))) ∧
      (∀ k i, Filter.Tendsto
        (fun z : ℂ ↦ ‖fderiv ℝ (u' k i) z - ((2 * α i) / ‖z‖ ^ 2) • innerSL ℝ z‖)
        (nhdsWithin 0 ({0}ᶜ)) (nhds 0)) ∧
      (∀ i, ∀ ε > 0, ∀ᶠ k in Filter.atTop,
        ∀ z ∈ Metric.sphere (0 : ℂ) (θ k),
          ‖fderiv ℝ (u' k i) z -
            ((-(∑ t : Fin m, K i t * diskMass (θ k) 0 (u' k t) - 2 * α i)) / (θ k) ^ 2) •
              innerSL ℝ z‖ * θ k ≤ ε)

theorem planarTodaGradientAsympStatement_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin m → ℝ) : PlanarTodaGradientAsympStatement K w =
      (∀ (α σ : Fin m → ℝ) (u : ℕ → Fin m → ℂ → ℝ) (C : ℝ) (badSet badSet' : ℕ → Set ℂ)
        (xk : ℕ → ℂ) (rk : ℕ → ℝ),
        (∀ i, -1 < α i) → (∑ i : Fin m, w i * α i = 0) →
        (∀ k, IsOriginSingularTodaSolOn K ⟨Metric.ball 0 1, isOpen_ball⟩ α (u k)) →
        (∀ k, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ∑ i : Fin m, w i * u k i z = C) →
        IsIsolatedOriginBlowUp α u →
        (∀ k, (badSet k).Finite) →
        (∃ C₀ : ℝ, ∀ k i, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ badSet k,
          u k i z + 2 * Real.log (Metric.infDist z (badSet k)) ≤ C₀) →
        (∀ k, badSet' k ⊆ badSet k ∧ (0 : ℂ) ∈ badSet' k ∧
          badSet' k ⊆ Metric.ball (xk k) (rk k) ∧ Metric.ball (xk k) (rk k) ⊆ Metric.ball 0 1) →
        (∀ k, 0 < rk k) →
        (∀ δ > 0, ∀ᶠ k in Filter.atTop,
          ∀ z₁ ∈ badSet' k, ∀ z₂ ∈ badSet k \ badSet' k,
            Metric.infDist z₁ (Metric.sphere (xk k) (rk k)) ≤
              δ * Metric.infDist z₂ (Metric.sphere (xk k) (rk k))) →
        (∀ i, HasFastDecayOn (fun k z ↦ u k i z) xk rk) →
        (∀ i, Filter.Tendsto (fun k ↦ diskMass (rk k) (xk k) (u k i))
          Filter.atTop (nhds (σ i))) →
        ∃ (u' : ℕ → Fin m → ℂ → ℝ) (C' θ : ℕ → ℝ),
          (∀ k, IsOriginSingularTodaSolOn K ⟨Metric.ball 0 1, isOpen_ball⟩ α (u' k)) ∧
          (∀ k, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ∑ i : Fin m, w i * u' k i z = C' k) ∧
          (∀ᶠ k in Filter.atTop, 0 < θ k) ∧ (∀ᶠ k in Filter.atTop, θ k < 1) ∧
          (∀ i, HasFastDecayOn (fun k z ↦ u' k i z) (fun _ ↦ 0) θ) ∧
          (∀ i, Filter.Tendsto (fun k ↦ diskMass (θ k) 0 (u' k i)) Filter.atTop (nhds (σ i))) ∧
          (∀ k i, Filter.Tendsto
            (fun z : ℂ ↦ ‖fderiv ℝ (u' k i) z - ((2 * α i) / ‖z‖ ^ 2) • innerSL ℝ z‖)
            (nhdsWithin 0 ({0}ᶜ)) (nhds 0)) ∧
          (∀ i, ∀ ε > 0, ∀ᶠ k in Filter.atTop,
            ∀ z ∈ Metric.sphere (0 : ℂ) (θ k),
              ‖fderiv ℝ (u' k i) z -
                ((-(∑ t : Fin m, K i t * diskMass (θ k) 0 (u' k t) - 2 * α i)) / (θ k) ^ 2) •
                  innerSL ℝ z‖ * θ k ≤ ε)) := rfl

@[simp, grind =] theorem planarTodaGradientAsympStatement_iff {m : ℕ}
    (K : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℝ) :
    PlanarTodaGradientAsympStatement K w ↔
      ∀ (α σ : Fin m → ℝ) (u : ℕ → Fin m → ℂ → ℝ) (C : ℝ) (badSet badSet' : ℕ → Set ℂ)
        (xk : ℕ → ℂ) (rk : ℕ → ℝ),
        (∀ i, -1 < α i) → (∑ i : Fin m, w i * α i = 0) →
        (∀ k, IsOriginSingularTodaSolOn K ⟨Metric.ball 0 1, isOpen_ball⟩ α (u k)) →
        (∀ k, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ∑ i : Fin m, w i * u k i z = C) →
        IsIsolatedOriginBlowUp α u →
        (∀ k, (badSet k).Finite) →
        (∃ C₀ : ℝ, ∀ k i, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ badSet k,
          u k i z + 2 * Real.log (Metric.infDist z (badSet k)) ≤ C₀) →
        (∀ k, badSet' k ⊆ badSet k ∧ (0 : ℂ) ∈ badSet' k ∧
          badSet' k ⊆ Metric.ball (xk k) (rk k) ∧ Metric.ball (xk k) (rk k) ⊆ Metric.ball 0 1) →
        (∀ k, 0 < rk k) →
        (∀ δ > 0, ∀ᶠ k in Filter.atTop,
          ∀ z₁ ∈ badSet' k, ∀ z₂ ∈ badSet k \ badSet' k,
            Metric.infDist z₁ (Metric.sphere (xk k) (rk k)) ≤
              δ * Metric.infDist z₂ (Metric.sphere (xk k) (rk k))) →
        (∀ i, HasFastDecayOn (fun k z ↦ u k i z) xk rk) →
        (∀ i, Filter.Tendsto (fun k ↦ diskMass (rk k) (xk k) (u k i))
          Filter.atTop (nhds (σ i))) →
        ∃ (u' : ℕ → Fin m → ℂ → ℝ) (C' θ : ℕ → ℝ),
          (∀ k, IsOriginSingularTodaSolOn K ⟨Metric.ball 0 1, isOpen_ball⟩ α (u' k)) ∧
          (∀ k, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ∑ i : Fin m, w i * u' k i z = C' k) ∧
          (∀ᶠ k in Filter.atTop, 0 < θ k) ∧ (∀ᶠ k in Filter.atTop, θ k < 1) ∧
          (∀ i, HasFastDecayOn (fun k z ↦ u' k i z) (fun _ ↦ 0) θ) ∧
          (∀ i, Filter.Tendsto (fun k ↦ diskMass (θ k) 0 (u' k i)) Filter.atTop (nhds (σ i))) ∧
          (∀ k i, Filter.Tendsto
            (fun z : ℂ ↦ ‖fderiv ℝ (u' k i) z - ((2 * α i) / ‖z‖ ^ 2) • innerSL ℝ z‖)
            (nhdsWithin 0 ({0}ᶜ)) (nhds 0)) ∧
          (∀ i, ∀ ε > 0, ∀ᶠ k in Filter.atTop,
            ∀ z ∈ Metric.sphere (0 : ℂ) (θ k),
              ‖fderiv ℝ (u' k i) z -
                ((-(∑ t : Fin m, K i t * diskMass (θ k) 0 (u' k t) - 2 * α i)) / (θ k) ^ 2) •
                  innerSL ℝ z‖ * θ k ≤ ε) := Iff.rfl

section ClosedSurfaceLocalization

variable {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℝ)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Local-to-global blow-up mass concentration on closed two-dimensional Riemannian manifolds
(Cui–Wei–Yang–Zhang, 2022), for positive smooth potentials `hk` bounded pointwise between
`0 < c₀ ≤ hk k i x ≤ C₀` and uniformly bounded in a covering finite-atlas `C^3(M)` norm
`ContMDiffMap.finiteAtlasSeminorm c K 3`. -/
def ClosedSurfaceTodaLocalizationStatement : Prop :=
  I.Boundaryless → CompactSpace M → PreconnectedSpace M → Module.finrank ℝ E = 2 →
  ∀ (S : Finset M) (α : M → Fin m → ℝ) (G : M → M → ℝ) (ρk : ℕ → Fin m → ℝ) (ρ : Fin m → ℝ)
    (hk : ℕ → Fin m → M → ℝ) (uk : ℕ → Fin m → M → ℝ),
    IsClosedSurfaceGreenFn I G → (∀ p ∈ S, ∀ i, -1 < α p i) →
    (∀ p ∈ S, ∑ i : Fin m, w i * α p i = 0) → (∀ k i, 0 ≤ ρk k i) →
    (∀ i, Filter.Tendsto (fun k ↦ ρk k i) Filter.atTop (nhds (ρ i))) →
    ∀ (hh_sm : ∀ k i, ContMDiff I 𝓘(ℝ) ∞ (hk k i)),
    (∃ c₀ C₀ : ℝ, 0 < c₀ ∧ ∀ k i x, c₀ ≤ hk k i x ∧ hk k i x ≤ C₀) →
    (∃ (N₀ : ℕ) (c : Fin N₀ → M)
      (K : ∀ a, TopologicalSpace.Compacts (extChartAt I (c a)).target) (C₃ : ℝ),
      (∀ y : M, ∃ a, ∃ hy : y ∈ (extChartAt I (c a)).source,
        (⟨extChartAt I (c a) y, (extChartAt I (c a)).map_source hy⟩ :
          (extChartAt I (c a)).target) ∈ interior (K a : Set (extChartAt I (c a)).target)) ∧
      ∀ k i, ContMDiffMap.finiteAtlasSeminorm c K 3 (by simp) ⟨hk k i, hh_sm k i⟩ ≤ C₃) →
    (∀ k, IsNormalizedManifoldTodaSol I K (ρk k) (hk k) S α G (uk k)) →
    (∀ k x, ∑ i : Fin m, w i * uk k i x = 0) → (¬ ∃ C : ℝ, ∀ k i x, |uk k i x| ≤ C) →
    ∃ (B : Finset M) (uLoc : M → ℕ → Fin m → ℂ → ℝ) (σLoc : M → Fin m → ℝ), B.Nonempty ∧
      (∀ p ∈ B,
        let αLoc : Fin m → ℝ := fun i ↦ @ite _ (p ∈ S) (Classical.propDecidable _) (α p i) 0
        (∀ k, IsOriginSingularTodaSolOn K ⟨Metric.ball 0 1, isOpen_ball⟩ αLoc (uLoc p k)) ∧
        (∀ k, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ∑ i : Fin m, w i * uLoc p k i z = 0) ∧
        IsIsolatedOriginBlowUp αLoc (uLoc p) ∧ HasLocalMassAt (uLoc p) (σLoc p)) ∧
      (∃ i : Fin m, ρ i = 2 * Real.pi * ∑ p ∈ B, σLoc p i)

theorem closedSurfaceTodaLocalizationStatement_def :
    ClosedSurfaceTodaLocalizationStatement K w I (M := M) =
      (I.Boundaryless → CompactSpace M → PreconnectedSpace M → Module.finrank ℝ E = 2 →
        ∀ (S : Finset M) (α : M → Fin m → ℝ) (G : M → M → ℝ) (ρk : ℕ → Fin m → ℝ) (ρ : Fin m → ℝ)
          (hk : ℕ → Fin m → M → ℝ) (uk : ℕ → Fin m → M → ℝ),
          IsClosedSurfaceGreenFn I G → (∀ p ∈ S, ∀ i, -1 < α p i) →
          (∀ p ∈ S, ∑ i : Fin m, w i * α p i = 0) → (∀ k i, 0 ≤ ρk k i) →
          (∀ i, Filter.Tendsto (fun k ↦ ρk k i) Filter.atTop (nhds (ρ i))) →
          ∀ (hh_sm : ∀ k i, ContMDiff I 𝓘(ℝ) ∞ (hk k i)),
          (∃ c₀ C₀ : ℝ, 0 < c₀ ∧ ∀ k i x, c₀ ≤ hk k i x ∧ hk k i x ≤ C₀) →
          (∃ (N₀ : ℕ) (c : Fin N₀ → M)
            (K : ∀ a, TopologicalSpace.Compacts (extChartAt I (c a)).target) (C₃ : ℝ),
            (∀ y : M, ∃ a, ∃ hy : y ∈ (extChartAt I (c a)).source,
              (⟨extChartAt I (c a) y, (extChartAt I (c a)).map_source hy⟩ :
                (extChartAt I (c a)).target) ∈
                interior (K a : Set (extChartAt I (c a)).target)) ∧
            ∀ k i,
              ContMDiffMap.finiteAtlasSeminorm c K 3 (by simp) ⟨hk k i, hh_sm k i⟩ ≤ C₃) →
          (∀ k, IsNormalizedManifoldTodaSol I K (ρk k) (hk k) S α G (uk k)) →
          (∀ k x, ∑ i : Fin m, w i * uk k i x = 0) → (¬ ∃ C : ℝ, ∀ k i x, |uk k i x| ≤ C) →
          ∃ (B : Finset M) (uLoc : M → ℕ → Fin m → ℂ → ℝ) (σLoc : M → Fin m → ℝ), B.Nonempty ∧
            (∀ p ∈ B,
              let αLoc : Fin m → ℝ := fun i ↦ @ite _ (p ∈ S) (Classical.propDecidable _) (α p i) 0
              (∀ k, IsOriginSingularTodaSolOn K ⟨Metric.ball 0 1, isOpen_ball⟩ αLoc (uLoc p k)) ∧
              (∀ k, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ∑ i : Fin m, w i * uLoc p k i z = 0) ∧
              IsIsolatedOriginBlowUp αLoc (uLoc p) ∧ HasLocalMassAt (uLoc p) (σLoc p)) ∧
            (∃ i : Fin m, ρ i = 2 * Real.pi * ∑ p ∈ B, σLoc p i)) := rfl

@[simp, grind =] theorem closedSurfaceTodaLocalizationStatement_iff :
    ClosedSurfaceTodaLocalizationStatement K w I (M := M) ↔
      I.Boundaryless → CompactSpace M → PreconnectedSpace M → Module.finrank ℝ E = 2 →
      ∀ (S : Finset M) (α : M → Fin m → ℝ) (G : M → M → ℝ) (ρk : ℕ → Fin m → ℝ) (ρ : Fin m → ℝ)
        (hk : ℕ → Fin m → M → ℝ) (uk : ℕ → Fin m → M → ℝ),
        IsClosedSurfaceGreenFn I G → (∀ p ∈ S, ∀ i, -1 < α p i) →
        (∀ p ∈ S, ∑ i : Fin m, w i * α p i = 0) → (∀ k i, 0 ≤ ρk k i) →
        (∀ i, Filter.Tendsto (fun k ↦ ρk k i) Filter.atTop (nhds (ρ i))) →
        ∀ (hh_sm : ∀ k i, ContMDiff I 𝓘(ℝ) ∞ (hk k i)),
        (∃ c₀ C₀ : ℝ, 0 < c₀ ∧ ∀ k i x, c₀ ≤ hk k i x ∧ hk k i x ≤ C₀) →
        (∃ (N₀ : ℕ) (c : Fin N₀ → M)
          (K : ∀ a, TopologicalSpace.Compacts (extChartAt I (c a)).target) (C₃ : ℝ),
          (∀ y : M, ∃ a, ∃ hy : y ∈ (extChartAt I (c a)).source,
            (⟨extChartAt I (c a) y, (extChartAt I (c a)).map_source hy⟩ :
              (extChartAt I (c a)).target) ∈
              interior (K a : Set (extChartAt I (c a)).target)) ∧
          ∀ k i, ContMDiffMap.finiteAtlasSeminorm c K 3 (by simp) ⟨hk k i, hh_sm k i⟩ ≤ C₃) →
        (∀ k, IsNormalizedManifoldTodaSol I K (ρk k) (hk k) S α G (uk k)) →
        (∀ k x, ∑ i : Fin m, w i * uk k i x = 0) → (¬ ∃ C : ℝ, ∀ k i x, |uk k i x| ≤ C) →
        ∃ (B : Finset M) (uLoc : M → ℕ → Fin m → ℂ → ℝ) (σLoc : M → Fin m → ℝ), B.Nonempty ∧
          (∀ p ∈ B,
            let αLoc : Fin m → ℝ := fun i ↦ @ite _ (p ∈ S) (Classical.propDecidable _) (α p i) 0
            (∀ k, IsOriginSingularTodaSolOn K ⟨Metric.ball 0 1, isOpen_ball⟩ αLoc (uLoc p k)) ∧
            (∀ k, ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ∑ i : Fin m, w i * uLoc p k i z = 0) ∧
            IsIsolatedOriginBlowUp αLoc (uLoc p) ∧ HasLocalMassAt (uLoc p) (σLoc p)) ∧
          (∃ i : Fin m, ρ i = 2 * Real.pi * ∑ p ∈ B, σLoc p i) := Iff.rfl

end ClosedSurfaceLocalization

end ExternalStatements

/-! ### 5. Non-Vacuity Positive and Negative Witnesses -/

section Witnesses

/-- Positive non-vacuity witness for `IsSingularTodaSolOn` on `Fin 2`. -/
theorem exists_isSingularTodaSolOn_witness :
    ∃ (K : Matrix (Fin 2) (Fin 2) ℝ) (α : Fin 1 → Fin 2 → ℝ) (u : Fin 2 → ℂ → ℝ),
      IsSingularTodaSolOn K (⊤ : Opens ℂ) (fun _ ↦ (0 : ℂ)) α u := by
  refine ⟨0, 0, 0, fun _ ↦ locallyIntegrableOn_const 0, fun _ ↦ ?_,
    fun _ ↦ contDiffOn_const, fun _ φ ↦ ?_⟩
  · simpa only [Pi.zero_apply, Real.exp_zero] using locallyIntegrableOn_const (1 : ℝ)
  · simp

/-- Negative non-vacuity witness for `IsSingularTodaSolOn` on `Fin 2`. -/
theorem exists_not_isSingularTodaSolOn_witness :
    ∃ (K : Matrix (Fin 2) (Fin 2) ℝ) (α : Fin 1 → Fin 2 → ℝ) (u : Fin 2 → ℂ → ℝ),
      ¬ IsSingularTodaSolOn K (⊤ : Opens ℂ) (fun _ ↦ (1 : ℂ)) α u := by
  let f : ℂ → ℝ := fun z ↦ if z = 0 then 1 else 0
  refine ⟨0, 0, fun _ ↦ f, fun h ↦ ?_⟩
  have hcont := (h.2.2.1 0).continuousOn
  have h0mem : (0 : ℂ) ∈ ((⊤ : Opens ℂ) : Set ℂ) \ Set.range (fun _ : Fin 1 ↦ (1 : ℂ)) := by simp
  have hopen : IsOpen (((⊤ : Opens ℂ) : Set ℂ) \ Set.range (fun _ : Fin 1 ↦ (1 : ℂ))) :=
    isOpen_univ.sdiff (Set.finite_range _).isClosed
  have hcat : ContinuousAt f 0 := hcont.continuousAt (hopen.mem_nhds h0mem)
  let seq : ℕ → ℂ := fun n ↦ (((n : ℝ) + 1)⁻¹ : ℝ)
  have htend : Filter.Tendsto seq Filter.atTop (nhds (0 : ℂ)) := by
    have hR : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq, Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hR
  have hzero : Filter.Tendsto (fun n ↦ f (seq n)) Filter.atTop (nhds (0 : ℝ)) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hne : seq n ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
    simp [f, hne]
  have hone : Filter.Tendsto (fun n ↦ f (seq n)) Filter.atTop (nhds (1 : ℝ)) := by
    simpa [f, Function.comp_def] using hcat.tendsto.comp htend
  exact zero_ne_one (tendsto_nhds_unique hzero hone)

/-- Positive non-vacuity witness for `HasFastDecayOn` on unit circles around `0`. -/
theorem exists_hasFastDecayOn_witness :
    ∃ (u : ℕ → ℂ → ℝ), HasFastDecayOn u (fun _ ↦ 0) (fun _ ↦ 1) := by
  refine ⟨fun k _ ↦ -(k : ℝ), fun k ↦ (k : ℝ), tendsto_natCast_atTop_atTop, fun k z hz ↦ ?_⟩
  simp only [Metric.mem_sphere, Complex.dist_eq, sub_zero] at hz; simp [hz]

/-- Positive non-vacuity witness for `HasSlowDecayOn` on unit circles around `0`. -/
theorem exists_hasSlowDecayOn_witness :
    ∃ (u : ℕ → ℂ → ℝ), HasSlowDecayOn u (fun _ ↦ 0) (fun _ ↦ 1) := by
  refine ⟨fun _ _ ↦ 0, 1, zero_lt_one, fun k z hz ↦ ?_⟩
  simp only [Metric.mem_sphere, Complex.dist_eq, sub_zero] at hz; simp [hz]

/-- Negative non-vacuity witness for `HasFastDecayOn` on unit circles around `0`. -/
theorem exists_not_hasFastDecayOn_witness :
    ∃ (u : ℕ → ℂ → ℝ), ¬ HasFastDecayOn u (fun _ ↦ 0) (fun _ ↦ 1) := by
  obtain ⟨u, hslow⟩ := exists_hasSlowDecayOn_witness
  exact ⟨u, fun hfast ↦ not_hasFastDecayOn_and_hasSlowDecayOn (fun _ ↦ zero_lt_one) ⟨hfast, hslow⟩⟩

/-- Negative non-vacuity witness for `HasSlowDecayOn` on unit circles around `0`. -/
theorem exists_not_hasSlowDecayOn_witness :
    ∃ (u : ℕ → ℂ → ℝ), ¬ HasSlowDecayOn u (fun _ ↦ 0) (fun _ ↦ 1) := by
  obtain ⟨u, hfast⟩ := exists_hasFastDecayOn_witness
  exact ⟨u, fun hslow ↦ not_hasFastDecayOn_and_hasSlowDecayOn (fun _ ↦ zero_lt_one) ⟨hfast, hslow⟩⟩

end Witnesses

end TauCeti.PDE
