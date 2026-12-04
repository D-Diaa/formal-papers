/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Turing Diffusion-Driven Instability for Three-Component Reaction-Diffusion Systems

This module develops the linear stability and dispersion analysis underlying diffusion-driven
(Turing) instability for reaction-diffusion systems on one-dimensional domains with homogeneous
Neumann boundary conditions, proved under standard Lean axioms:

1. **One-dimensional Neumann cosine eigenmodes**: `PaperLib.Analysis.PDE.neumannCosineMode` and
   `PaperLib.Analysis.PDE.neumannWavenumber`, smoothness (`contDiff_neumannCosineMode`), first and
   second spatial derivatives (`hasDerivAt_neumannCosineMode`,
   `iteratedDeriv_two_neumannCosineMode`), and vanishing boundary derivatives at `0` and `L`
   (`deriv_neumannCosineMode_neumannWavenumber_zero`,
   `deriv_neumannCosineMode_neumannWavenumber_right`).
2. **Linearized reaction-diffusion mode equivalence**: `PaperLib.Analysis.PDE.cosineModeAnsatz`,
   the spatially `C^2` pointwise classical PDE predicates
   `PaperLib.Analysis.PDE.IsLinearizedReactionDiffusionModeOn` (on an arbitrary spatial domain
   `Ω : Set ℝ`) and `PaperLib.Analysis.PDE.IsLinearizedReactionDiffusionMode` (globally on `ℝ`),
   equivalence with the dispersion eigenproblem
   (`isLinearizedReactionDiffusionModeOn_cosineModeAnsatz_iff`,
   `isLinearizedReactionDiffusionMode_cosineModeAnsatz_iff`), and Neumann boundary preservation
   (`isLinearizedReactionDiffusionModeOn_neumann_cosineModeAnsatz_iff`,
   `isLinearizedReactionDiffusionMode_neumann_cosineModeAnsatz_iff`).
3. **Three-component dispersion polynomial and Turing instability**:
   `PaperLib.Analysis.PDE.dispersionMatrix`, equal-diffusivity preservation of Hurwitz stability
   (`isHurwitzStable_dispersionMatrix_const`, `dispersionP0_const_pos`), the cubic dispersion
   coefficients `PaperLib.Analysis.PDE.dispersionP2`, `PaperLib.Analysis.PDE.dispersionP1`, and
   `PaperLib.Analysis.PDE.dispersionP0` with explicit polynomial expansions in the squared
   wavenumber `k ^ 2`, exact characteristic polynomial factorization
   (`charpoly_dispersionMatrix`), homogeneous Hurwitz equivalence
   (`isHurwitzStable_iff_dispersion`), mode-wise Routh-Hurwitz characterization
   (`isHurwitzStable_dispersionMatrix_iff`, `not_isHurwitzStable_dispersionMatrix_iff`), real
   positive eigenvalue and eigenvector extraction when `p₀(k²) < 0`
   (`exists_pos_eigenvalue_of_dispersionP0_neg`), and growing Neumann mode construction
   (`exists_growing_neumann_cosineModeAnsatz_of_dispersionP0_neg`).
4. **Critical Turing wavenumber minimization for arbitrary positive diffusivities**:
   `PaperLib.Analysis.PDE.turingDiscriminant`, `PaperLib.Analysis.PDE.turingCriticalWaveSq`, and
   `PaperLib.Analysis.PDE.turingLowerCriticalWaveSq` for general diffusivity profiles
   `d : Fin 3 → ℝ` with `0 < d 0 * d 1 * d 2`, differentiation of `dispersionP0`
   (`hasDerivAt_dispersionP0`, `deriv_dispersionP0_turingCriticalWaveSq_eq_zero`), exact
   equivalence for existence of a negative-dispersion wavenumber (`exists_dispersionP0_neg_iff`),
   global minimization on `[0, ∞)` (`isMinOn_dispersionP0_turingCriticalWaveSq`,
   `isMinOn_dispersionP0_of_exists_neg`), threshold nonnegativity
   (`dispersionP0_nonneg_of_threshold`), and large-domain unstable Neumann mode existence
   (`exists_neumann_turingInstability_of_dispersionP0_neg`).

## Main definitions

* `PaperLib.Analysis.PDE.neumannCosineMode`, `PaperLib.Analysis.PDE.neumannWavenumber`
* `PaperLib.Analysis.PDE.cosineModeAnsatz`,
  `PaperLib.Analysis.PDE.IsLinearizedReactionDiffusionModeOn`,
  `PaperLib.Analysis.PDE.IsLinearizedReactionDiffusionMode`
* `PaperLib.Analysis.PDE.dispersionMatrix`, `PaperLib.Analysis.PDE.dispersionP2`,
  `PaperLib.Analysis.PDE.dispersionP1`, `PaperLib.Analysis.PDE.dispersionP0`
* `PaperLib.Analysis.PDE.turingDiscriminant`, `PaperLib.Analysis.PDE.turingCriticalWaveSq`,
  `PaperLib.Analysis.PDE.turingLowerCriticalWaveSq`

## Main results

* `PaperLib.Analysis.PDE.contDiff_neumannCosineMode`,
  `PaperLib.Analysis.PDE.iteratedDeriv_two_neumannCosineMode`,
  `PaperLib.Analysis.PDE.deriv_neumannCosineMode_neumannWavenumber_zero`,
  `PaperLib.Analysis.PDE.deriv_neumannCosineMode_neumannWavenumber_right`
* `PaperLib.Analysis.PDE.isLinearizedReactionDiffusionModeOn_cosineModeAnsatz_iff`,
  `PaperLib.Analysis.PDE.isLinearizedReactionDiffusionMode_cosineModeAnsatz_iff`,
  `PaperLib.Analysis.PDE.isLinearizedReactionDiffusionModeOn_neumann_cosineModeAnsatz_iff`,
  `PaperLib.Analysis.PDE.isLinearizedReactionDiffusionMode_neumann_cosineModeAnsatz_iff`
* `PaperLib.Analysis.PDE.isHurwitzStable_dispersionMatrix_const`,
  `PaperLib.Analysis.PDE.dispersionP0_const_pos`,
  `PaperLib.Analysis.PDE.charpoly_dispersionMatrix`,
  `PaperLib.Analysis.PDE.isHurwitzStable_dispersionMatrix_iff`,
  `PaperLib.Analysis.PDE.isHurwitzStable_iff_dispersion`,
  `PaperLib.Analysis.PDE.exists_pos_eigenvalue_of_dispersionP0_neg`,
  `PaperLib.Analysis.PDE.exists_growing_neumann_cosineModeAnsatz_of_dispersionP0_neg`
* `PaperLib.Analysis.PDE.deriv_dispersionP0_turingCriticalWaveSq_eq_zero`,
  `PaperLib.Analysis.PDE.isMinOn_dispersionP0_turingCriticalWaveSq`,
  `PaperLib.Analysis.PDE.exists_dispersionP0_neg_iff`,
  `PaperLib.Analysis.PDE.isMinOn_dispersionP0_of_exists_neg`,
  `PaperLib.Analysis.PDE.dispersionP0_nonneg_of_threshold`,
  `PaperLib.Analysis.PDE.exists_neumann_turingInstability_of_dispersionP0_neg`

## References

* A. M. Turing, *The chemical basis of morphogenesis*, Phil. Trans. R. Soc. Lond. B **237** (1952),
  37–72, `doi:10.1098/rstb.1952.0012`.
* J. D. Murray, *Mathematical Biology II: Spatial Models and Biomedical Applications*, 3rd ed.,
  Springer, 2003, `doi:10.1007/b98869`.
* J. Smoller, *Shock Waves and Reaction-Diffusion Equations*, 2nd ed., Springer, 1994,
  `doi:10.1007/978-1-4612-0873-0`.
* R. A. Satnoianu, M. Menzinger, and P. K. Maini, *Turing instabilities in general systems*,
  J. Math. Biol. **41** (2000), 493–512, `doi:10.1007/s002850000056`.
-/

public section

noncomputable section

open Filter Matrix Polynomial Set
open scoped Topology

namespace PaperLib.Analysis.PDE

/-! ### 1. One-Dimensional Neumann Cosine Eigenmodes -/

section NeumannCosineMode

/-- One-dimensional spatial cosine mode `x ↦ cos (k * x)` with wavenumber `k : ℝ`. -/
def neumannCosineMode (k x : ℝ) : ℝ :=
  Real.cos (k * x)

/-- Evaluation formula for `PaperLib.Analysis.PDE.neumannCosineMode`. -/
@[simp, grind =]
theorem neumannCosineMode_apply (k x : ℝ) :
    neumannCosineMode k x = Real.cos (k * x) := by rfl

/-- Discrete `n`-th homogeneous Neumann wavenumber `n * π / L` on the interval `(0, L)`. -/
def neumannWavenumber (L : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * Real.pi / L

/-- Evaluation formula for `PaperLib.Analysis.PDE.neumannWavenumber`. -/
@[simp, grind =]
theorem neumannWavenumber_apply (L : ℝ) (n : ℕ) :
    neumannWavenumber L n = (n : ℝ) * Real.pi / L := by rfl

/-- Smoothness (`C^∞`) of the one-dimensional spatial cosine mode `neumannCosineMode k`. -/
theorem contDiff_neumannCosineMode (k : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (neumannCosineMode k) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Real.cos (k * x))
  exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

/-- First spatial derivative of `neumannCosineMode k` at `x`. -/
theorem hasDerivAt_neumannCosineMode (k x : ℝ) :
    HasDerivAt (neumannCosineMode k) (-k * Real.sin (k * x)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ k * y) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (k * y)) (-Real.sin (k * x) * k) x :=
    (Real.hasDerivAt_cos (k * x)).comp x hlin
  change HasDerivAt (fun y : ℝ ↦ Real.cos (k * y)) (-k * Real.sin (k * x)) x
  exact hcos.congr_deriv (by ring)

/-- Derivative formula `deriv (neumannCosineMode k) x = -k * Real.sin (k * x)`. -/
theorem deriv_neumannCosineMode (k x : ℝ) :
    deriv (neumannCosineMode k) x = -k * Real.sin (k * x) :=
  (hasDerivAt_neumannCosineMode k x).deriv

/-- Derivative of `deriv (neumannCosineMode k)` at `x`, showing the eigenvalue relation
`-(k ^ 2) * neumannCosineMode k x`. -/
theorem hasDerivAt_deriv_neumannCosineMode (k x : ℝ) :
    HasDerivAt (deriv (neumannCosineMode k)) (-(k ^ 2) * neumannCosineMode k x) x := by
  have hfn : deriv (neumannCosineMode k) = fun y : ℝ ↦ -k * Real.sin (k * y) :=
    funext fun y ↦ deriv_neumannCosineMode k y
  rw [hfn]
  have hlin : HasDerivAt (fun y : ℝ ↦ k * y) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (k * y)) (Real.cos (k * x) * k) x :=
    (Real.hasDerivAt_sin (k * x)).comp x hlin
  refine (hsin.const_mul (-k)).congr_deriv ?_
  rw [neumannCosineMode_apply]
  ring

/-- Second iterated derivative eigenvalue relation for `neumannCosineMode k`:
`iteratedDeriv 2 (neumannCosineMode k) x = -(k ^ 2) * neumannCosineMode k x`. -/
theorem iteratedDeriv_two_neumannCosineMode (k x : ℝ) :
    iteratedDeriv 2 (neumannCosineMode k) x = -(k ^ 2) * neumannCosineMode k x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_neumannCosineMode k x).deriv

/-- Homogeneous Neumann derivative condition at the left endpoint `x = 0` for arbitrary `k : ℝ`. -/
theorem deriv_neumannCosineMode_zero (k : ℝ) :
    deriv (neumannCosineMode k) 0 = 0 := by
  rw [deriv_neumannCosineMode, mul_zero, Real.sin_zero, mul_zero]

/-- Homogeneous Neumann boundary condition at `x = 0` for the discrete mode
`neumannWavenumber L n`. -/
theorem deriv_neumannCosineMode_neumannWavenumber_zero (L : ℝ) (n : ℕ) :
    deriv (neumannCosineMode (neumannWavenumber L n)) 0 = 0 :=
  deriv_neumannCosineMode_zero (neumannWavenumber L n)

/-- Homogeneous Neumann boundary condition at `x = L` (`L ≠ 0`) for the discrete mode
`neumannWavenumber L n`. -/
theorem deriv_neumannCosineMode_neumannWavenumber_right {L : ℝ} (hL : L ≠ 0) (n : ℕ) :
    deriv (neumannCosineMode (neumannWavenumber L n)) L = 0 := by
  rw [deriv_neumannCosineMode, neumannWavenumber_apply, div_mul_cancel₀ _ hL,
    Real.sin_nat_mul_pi, mul_zero]

end NeumannCosineMode

/-! ### 2. Linearized Reaction-Diffusion PDE Mode Equivalence -/

section ReactionDiffusionMode

/-- Separated cosine spatial-exponential mode ansatz `(x, t) ↦ exp (lam * t) * cos (k * x) • ξ`
for an `m`-component reaction-diffusion perturbation. -/
def cosineModeAnsatz {m : ℕ} (ξ : Fin m → ℝ) (lam k x t : ℝ) : Fin m → ℝ :=
  fun i ↦ Real.exp (lam * t) * Real.cos (k * x) * ξ i

/-- Componentwise evaluation of `PaperLib.Analysis.PDE.cosineModeAnsatz`. -/
@[simp, grind =]
theorem cosineModeAnsatz_apply {m : ℕ} (ξ : Fin m → ℝ) (lam k x t : ℝ) (i : Fin m) :
    cosineModeAnsatz ξ lam k x t i = Real.exp (lam * t) * Real.cos (k * x) * ξ i := by rfl

/-- Classical pointwise linearized reaction-diffusion system `∂_t Z = J Z + diag(d) ∂_{xx} Z`
on a spatial domain `Ω ⊆ ℝ` (for all times `t : ℝ`), requiring spatial `C^2` regularity at every
`x ∈ Ω` so that `iteratedDeriv 2` is the genuine classical second spatial derivative. -/
def IsLinearizedReactionDiffusionModeOn {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ)
    (Ω : Set ℝ) (Z : ℝ → ℝ → Fin m → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t i,
    ContDiffAt ℝ 2 (fun y ↦ Z y t i) x ∧
    HasDerivAt (fun s ↦ Z x s i)
      ((J *ᵥ Z x t) i + d i * iteratedDeriv 2 (fun y ↦ Z y t i) x) t

/-- Equational characterization of `PaperLib.Analysis.PDE.IsLinearizedReactionDiffusionModeOn`. -/
@[grind =]
theorem isLinearizedReactionDiffusionModeOn_iff {m : ℕ} {J : Matrix (Fin m) (Fin m) ℝ}
    {d : Fin m → ℝ} {Ω : Set ℝ} {Z : ℝ → ℝ → Fin m → ℝ} :
    IsLinearizedReactionDiffusionModeOn J d Ω Z ↔
      ∀ x ∈ Ω, ∀ t i,
        ContDiffAt ℝ 2 (fun y ↦ Z y t i) x ∧
        HasDerivAt (fun s ↦ Z x s i)
          ((J *ᵥ Z x t) i + d i * iteratedDeriv 2 (fun y ↦ Z y t i) x) t := by rfl

/-- Domain restriction monotonicity for `IsLinearizedReactionDiffusionModeOn`. -/
theorem IsLinearizedReactionDiffusionModeOn.mono {m : ℕ} {J : Matrix (Fin m) (Fin m) ℝ}
    {d : Fin m → ℝ} {Ω₁ Ω₂ : Set ℝ} {Z : ℝ → ℝ → Fin m → ℝ}
    (h : IsLinearizedReactionDiffusionModeOn J d Ω₂ Z) (hΩ : Ω₁ ⊆ Ω₂) :
    IsLinearizedReactionDiffusionModeOn J d Ω₁ Z := by
  exact fun x hx t i ↦ h x (hΩ hx) t i

/-- Global classical pointwise linearized reaction-diffusion system
`∂_t Z = J Z + diag(d) ∂_{xx} Z` on `ℝ × ℝ`, requiring spatial `C^2` regularity on `ℝ` for every
time `t` and component `i`. -/
def IsLinearizedReactionDiffusionMode {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ)
    (Z : ℝ → ℝ → Fin m → ℝ) : Prop :=
  (∀ t i, ContDiff ℝ 2 (fun y ↦ Z y t i)) ∧
  ∀ x t i,
    HasDerivAt (fun s ↦ Z x s i)
      ((J *ᵥ Z x t) i + d i * iteratedDeriv 2 (fun y ↦ Z y t i) x) t

/-- Equational characterization of `PaperLib.Analysis.PDE.IsLinearizedReactionDiffusionMode`. -/
@[grind =]
theorem isLinearizedReactionDiffusionMode_iff {m : ℕ} {J : Matrix (Fin m) (Fin m) ℝ}
    {d : Fin m → ℝ} {Z : ℝ → ℝ → Fin m → ℝ} :
    IsLinearizedReactionDiffusionMode J d Z ↔
      (∀ t i, ContDiff ℝ 2 (fun y ↦ Z y t i)) ∧
      ∀ x t i,
        HasDerivAt (fun s ↦ Z x s i)
          ((J *ᵥ Z x t) i + d i * iteratedDeriv 2 (fun y ↦ Z y t i) x) t := by rfl

/-- Equivalence between `IsLinearizedReactionDiffusionMode` and
`IsLinearizedReactionDiffusionModeOn` on `Set.univ`. -/
theorem isLinearizedReactionDiffusionMode_iff_on_univ {m : ℕ} {J : Matrix (Fin m) (Fin m) ℝ}
    {d : Fin m → ℝ} {Z : ℝ → ℝ → Fin m → ℝ} :
    IsLinearizedReactionDiffusionMode J d Z ↔
      IsLinearizedReactionDiffusionModeOn J d Set.univ Z := by
  constructor
  · intro ⟨hreg, hpde⟩ x _ t i
    exact ⟨(hreg t i).contDiffAt, hpde x t i⟩
  · intro h
    refine ⟨fun t i ↦ contDiff_iff_contDiffAt.mpr fun x ↦ (h x (mem_univ x) t i).1,
      fun x t i ↦ (h x (mem_univ x) t i).2⟩

/-- Spatial smoothness (`C^∞`) of `cosineModeAnsatz ξ lam k`. -/
theorem contDiff_cosineModeAnsatz_x {m : ℕ} (ξ : Fin m → ℝ) (lam k t : ℝ) (i : Fin m) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ cosineModeAnsatz ξ lam k y t i) := by
  have hfun :
      (fun y : ℝ ↦ cosineModeAnsatz ξ lam k y t i) =
        fun y : ℝ ↦ (Real.exp (lam * t) * ξ i) * neumannCosineMode k y := by
    ext y
    rw [cosineModeAnsatz_apply, neumannCosineMode_apply]
    ring
  rw [hfun]
  exact contDiff_const.mul (contDiff_neumannCosineMode k)

/-- Temporal derivative of `cosineModeAnsatz ξ lam k` at `(x, t, i)`. -/
theorem hasDerivAt_cosineModeAnsatz_t {m : ℕ} (ξ : Fin m → ℝ) (lam k x t : ℝ) (i : Fin m) :
    HasDerivAt (fun s ↦ cosineModeAnsatz ξ lam k x s i)
      (lam * cosineModeAnsatz ξ lam k x t i) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
    simpa using (hasDerivAt_id t).const_mul lam
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (Real.exp (lam * t) * lam) t :=
    hlin.exp
  have hmul := (hexp.mul_const (Real.cos (k * x))).mul_const (ξ i)
  refine hmul.congr_deriv ?_
  rw [cosineModeAnsatz_apply]
  ring

/-- Second spatial derivative of `cosineModeAnsatz ξ lam k` at `(x, t, i)`. -/
theorem iteratedDeriv_two_cosineModeAnsatz_x {m : ℕ} (ξ : Fin m → ℝ) (lam k x t : ℝ)
    (i : Fin m) :
    iteratedDeriv 2 (fun y ↦ cosineModeAnsatz ξ lam k y t i) x =
      -(k ^ 2) * cosineModeAnsatz ξ lam k x t i := by
  have hfun :
      (fun y : ℝ ↦ cosineModeAnsatz ξ lam k y t i) =
        fun y : ℝ ↦ (Real.exp (lam * t) * ξ i) * neumannCosineMode k y := by
    ext y
    rw [cosineModeAnsatz_apply, neumannCosineMode_apply]
    ring
  rw [hfun, iteratedDeriv_const_mul_field (Real.exp (lam * t) * ξ i) (neumannCosineMode k),
    iteratedDeriv_two_neumannCosineMode, neumannCosineMode_apply, cosineModeAnsatz_apply]
  ring

private lemma mulVec_cosineModeAnsatz {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ) (ξ : Fin m → ℝ)
    (lam k x t : ℝ) (i : Fin m) :
    (J *ᵥ cosineModeAnsatz ξ lam k x t) i =
      Real.exp (lam * t) * Real.cos (k * x) * (J *ᵥ ξ) i := by
  simp only [Matrix.mulVec, dotProduct, cosineModeAnsatz_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Linearized reaction-diffusion mode equivalence on a spatial domain `Ω`**: whenever `Ω`
contains a point `x₀` with `Real.cos (k * x₀) ≠ 0`, the separated cosine-exponential ansatz
`cosineModeAnsatz ξ lam k` solves the linearized reaction-diffusion PDE on `Ω` if and only if
`(J - k ^ 2 • Matrix.diagonal d) *ᵥ ξ = lam • ξ`. -/
theorem isLinearizedReactionDiffusionModeOn_cosineModeAnsatz_iff {m : ℕ}
    (J : Matrix (Fin m) (Fin m) ℝ) (d ξ : Fin m → ℝ) (lam k : ℝ) {Ω : Set ℝ}
    (hΩ : ∃ x₀ ∈ Ω, Real.cos (k * x₀) ≠ 0) :
    IsLinearizedReactionDiffusionModeOn J d Ω (cosineModeAnsatz ξ lam k) ↔
      (J - k ^ 2 • Matrix.diagonal d) *ᵥ ξ = lam • ξ := by
  rw [isLinearizedReactionDiffusionModeOn_iff]
  have hrhs (x t : ℝ) (i : Fin m) :
      (J *ᵥ cosineModeAnsatz ξ lam k x t) i +
          d i * iteratedDeriv 2 (fun y ↦ cosineModeAnsatz ξ lam k y t i) x =
        Real.exp (lam * t) * Real.cos (k * x) *
          ((J - k ^ 2 • Matrix.diagonal d) *ᵥ ξ) i := by
    rw [mulVec_cosineModeAnsatz, iteratedDeriv_two_cosineModeAnsatz_x, cosineModeAnsatz_apply,
      Matrix.sub_mulVec, Matrix.smul_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
    ring
  constructor
  · intro hmode
    obtain ⟨x₀, hx₀, hcos⟩ := hΩ
    ext i
    have h0 := (hmode x₀ hx₀ 0 i).2
    have ht := hasDerivAt_cosineModeAnsatz_t ξ lam k x₀ 0 i
    have heq := ht.unique h0
    rw [hrhs x₀ 0 i, cosineModeAnsatz_apply, mul_zero, Real.exp_zero, one_mul] at heq
    have hmul :
        Real.cos (k * x₀) * ((J - k ^ 2 • Matrix.diagonal d) *ᵥ ξ) i =
          Real.cos (k * x₀) * (lam * ξ i) := by
      linarith
    exact mul_left_cancel₀ hcos hmul
  · intro heig x _ t i
    refine ⟨(contDiff_cosineModeAnsatz_x ξ lam k t i).contDiffAt.of_le (by simp), ?_⟩
    have hcoord := congrFun heig i
    rw [Pi.smul_apply, smul_eq_mul] at hcoord
    refine (hasDerivAt_cosineModeAnsatz_t ξ lam k x t i).congr_deriv ?_
    rw [hrhs x t i, hcoord, cosineModeAnsatz_apply]
    ring

/-- **Global linearized reaction-diffusion mode equivalence**: the separated cosine-exponential
ansatz `cosineModeAnsatz ξ lam k` solves the linearized reaction-diffusion PDE on `ℝ × ℝ` if and
only if `(J - k ^ 2 • Matrix.diagonal d) *ᵥ ξ = lam • ξ`. (In particular, for `ξ ≠ 0`, `lam` is a
real eigenvalue of `J - k ^ 2 • Matrix.diagonal d` with eigenvector `ξ`.) -/
theorem isLinearizedReactionDiffusionMode_cosineModeAnsatz_iff {m : ℕ}
    (J : Matrix (Fin m) (Fin m) ℝ) (d ξ : Fin m → ℝ) (lam k : ℝ) :
    IsLinearizedReactionDiffusionMode J d (cosineModeAnsatz ξ lam k) ↔
      (J - k ^ 2 • Matrix.diagonal d) *ᵥ ξ = lam • ξ := by
  rw [isLinearizedReactionDiffusionMode_iff_on_univ]
  exact isLinearizedReactionDiffusionModeOn_cosineModeAnsatz_iff J d ξ lam k
    ⟨0, mem_univ 0, by simp⟩

/-- First spatial derivative of `cosineModeAnsatz ξ lam k` with respect to `x`. -/
theorem hasDerivAt_cosineModeAnsatz_x {m : ℕ} (ξ : Fin m → ℝ) (lam k x t : ℝ) (i : Fin m) :
    HasDerivAt (fun y ↦ cosineModeAnsatz ξ lam k y t i)
      (-k * Real.exp (lam * t) * Real.sin (k * x) * ξ i) x := by
  have hfun :
      (fun y : ℝ ↦ cosineModeAnsatz ξ lam k y t i) =
        fun y : ℝ ↦ (Real.exp (lam * t) * ξ i) * neumannCosineMode k y := by
    ext y
    rw [cosineModeAnsatz_apply, neumannCosineMode_apply]
    ring
  rw [hfun]
  refine ((hasDerivAt_neumannCosineMode k x).const_mul (Real.exp (lam * t) * ξ i)).congr_deriv ?_
  ring

/-- Vanishing spatial derivative at `x = 0` for `cosineModeAnsatz`. -/
theorem deriv_cosineModeAnsatz_zero {m : ℕ} (ξ : Fin m → ℝ) (lam k t : ℝ) (i : Fin m) :
    deriv (fun y ↦ cosineModeAnsatz ξ lam k y t i) 0 = 0 := by
  rw [(hasDerivAt_cosineModeAnsatz_x ξ lam k 0 t i).deriv, mul_zero, Real.sin_zero,
    mul_zero, zero_mul]

/-- Vanishing spatial derivative at `x = L` (`L ≠ 0`) for `cosineModeAnsatz` with wavenumber
`neumannWavenumber L n`. -/
theorem deriv_cosineModeAnsatz_neumannWavenumber_right {m : ℕ} (ξ : Fin m → ℝ) (lam : ℝ)
    {L : ℝ} (hL : L ≠ 0) (n : ℕ) (t : ℝ) (i : Fin m) :
    deriv (fun y ↦ cosineModeAnsatz ξ lam (neumannWavenumber L n) y t i) L = 0 := by
  rw [(hasDerivAt_cosineModeAnsatz_x ξ lam (neumannWavenumber L n) L t i).deriv,
    neumannWavenumber_apply, div_mul_cancel₀ _ hL, Real.sin_nat_mul_pi, mul_zero, zero_mul]

/-- Combined PDE on `[0, L]` (`0 < L`) and homogeneous Neumann boundary equivalence for the
`n`-th cosine mode. -/
theorem isLinearizedReactionDiffusionModeOn_neumann_cosineModeAnsatz_iff {m : ℕ}
    (J : Matrix (Fin m) (Fin m) ℝ) (d ξ : Fin m → ℝ) (lam : ℝ) {L : ℝ} (hL : 0 < L) (n : ℕ) :
    (IsLinearizedReactionDiffusionModeOn J d (Set.Icc 0 L)
        (cosineModeAnsatz ξ lam (neumannWavenumber L n)) ∧
      ∀ t i,
        deriv (fun y ↦ cosineModeAnsatz ξ lam (neumannWavenumber L n) y t i) 0 = 0 ∧
        deriv (fun y ↦ cosineModeAnsatz ξ lam (neumannWavenumber L n) y t i) L = 0) ↔
      (J - (neumannWavenumber L n) ^ 2 • Matrix.diagonal d) *ᵥ ξ = lam • ξ := by
  have hΩ : ∃ x₀ ∈ Set.Icc 0 L, Real.cos (neumannWavenumber L n * x₀) ≠ 0 :=
    ⟨0, Set.left_mem_Icc.mpr hL.le, by simp⟩
  constructor
  · intro h
    exact (isLinearizedReactionDiffusionModeOn_cosineModeAnsatz_iff J d ξ lam
      (neumannWavenumber L n) hΩ).mp h.1
  · intro h
    refine ⟨(isLinearizedReactionDiffusionModeOn_cosineModeAnsatz_iff J d ξ lam
      (neumannWavenumber L n) hΩ).mpr h, fun t i ↦ ⟨?_, ?_⟩⟩
    · exact deriv_cosineModeAnsatz_zero ξ lam (neumannWavenumber L n) t i
    · exact deriv_cosineModeAnsatz_neumannWavenumber_right ξ lam hL.ne' n t i

/-- Combined global PDE and homogeneous Neumann boundary equivalence on `(0, L)` (`L ≠ 0`) for the
`n`-th cosine mode. -/
theorem isLinearizedReactionDiffusionMode_neumann_cosineModeAnsatz_iff {m : ℕ}
    (J : Matrix (Fin m) (Fin m) ℝ) (d ξ : Fin m → ℝ) (lam : ℝ) {L : ℝ} (hL : L ≠ 0) (n : ℕ) :
    (IsLinearizedReactionDiffusionMode J d (cosineModeAnsatz ξ lam (neumannWavenumber L n)) ∧
      ∀ t i,
        deriv (fun y ↦ cosineModeAnsatz ξ lam (neumannWavenumber L n) y t i) 0 = 0 ∧
        deriv (fun y ↦ cosineModeAnsatz ξ lam (neumannWavenumber L n) y t i) L = 0) ↔
      (J - (neumannWavenumber L n) ^ 2 • Matrix.diagonal d) *ᵥ ξ = lam • ξ := by
  constructor
  · intro h
    exact (isLinearizedReactionDiffusionMode_cosineModeAnsatz_iff J d ξ lam
      (neumannWavenumber L n)).mp h.1
  · intro h
    refine ⟨(isLinearizedReactionDiffusionMode_cosineModeAnsatz_iff J d ξ lam
      (neumannWavenumber L n)).mpr h, fun t i ↦ ⟨?_, ?_⟩⟩
    · exact deriv_cosineModeAnsatz_zero ξ lam (neumannWavenumber L n) t i
    · exact deriv_cosineModeAnsatz_neumannWavenumber_right ξ lam hL n t i

end ReactionDiffusionMode

/-! ### 3. Three-Component Dispersion Relation and Turing Instability -/

section DispersionRelation

/-- Mode-dependent dispersion matrix `J - kSq • Matrix.diagonal d` at squared wavenumber
`kSq = k ^ 2`. -/
def dispersionMatrix {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ) (kSq : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  J - kSq • Matrix.diagonal d

/-- Matrix-level formula for `PaperLib.Analysis.PDE.dispersionMatrix`. -/
theorem dispersionMatrix_eq {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ) (kSq : ℝ) :
    dispersionMatrix J d kSq = J - kSq • Matrix.diagonal d := by rfl

/-- Entrywise evaluation of `PaperLib.Analysis.PDE.dispersionMatrix`. -/
@[simp, grind =]
theorem dispersionMatrix_apply {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ)
    (kSq : ℝ) (i j : Fin m) :
    dispersionMatrix J d kSq i j = J i j - kSq * (if i = j then d i else 0) := by
  simp [dispersionMatrix_eq, Matrix.diagonal_apply]

/-- At `kSq = 0`, `dispersionMatrix J d 0` reduces to the reaction Jacobian `J`. -/
@[simp, grind =]
theorem dispersionMatrix_zero {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ) :
    dispersionMatrix J d 0 = J := by
  simp [dispersionMatrix_eq]

/-- **Equal-diffusivity stability**: if `J` is Hurwitz stable, then adding equal nonnegative
diffusion `d = fun _ ↦ D` (`0 ≤ D`) preserves Hurwitz stability at every squared wavenumber
`kSq ≥ 0`. In particular, equal diffusivities never produce Turing instability. -/
theorem isHurwitzStable_dispersionMatrix_const {m : ℕ} {J : Matrix (Fin m) (Fin m) ℝ}
    (hJ : J.IsHurwitzStable) {D kSq : ℝ} (hD : 0 ≤ D) (hk : 0 ≤ kSq) :
    (dispersionMatrix J (fun _ ↦ D) kSq).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector] at hJ ⊢
  intro z v hv heig
  have hJ_eig : (J.map (algebraMap ℝ ℂ)) *ᵥ v = (z + ((kSq * D : ℝ) : ℂ)) • v := by
    ext i
    have hcoord := congrFun heig i
    have hmat :
        ((dispersionMatrix J (fun _ ↦ D) kSq).map (algebraMap ℝ ℂ) *ᵥ v) i =
          ((J.map (algebraMap ℝ ℂ)) *ᵥ v) i - ((kSq * D : ℝ) : ℂ) * v i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, dispersionMatrix_apply,
        Complex.coe_algebraMap]
      have hsum :
          ∑ x : Fin m, (↑(J i x - kSq * if i = x then D else 0) : ℂ) * v x =
            ∑ x : Fin m, (↑(J i x) : ℂ) * v x -
              ∑ x : Fin m, (if i = x then (↑(kSq * D) : ℂ) * v x else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hix : i = x <;> simp [hix, sub_mul, mul_assoc]
      rw [hsum, Finset.sum_ite_eq]
      simp
    rw [hmat, Pi.smul_apply, smul_eq_mul] at hcoord
    rw [Pi.smul_apply, smul_eq_mul, add_mul]
    linear_combination hcoord
  have hre := hJ (z + ((kSq * D : ℝ) : ℂ)) v hv hJ_eig
  simp only [Complex.add_re, Complex.ofReal_re] at hre
  have hprod : 0 ≤ kSq * D := mul_nonneg hk hD
  linarith

/-- Quadratic coefficient `p₂(k²) = -tr(J - k² diag(d))` of the 3-component dispersion
characteristic polynomial. -/
def dispersionP2 (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) (kSq : ℝ) : ℝ :=
  -(dispersionMatrix J d kSq).trace

/-- Trace expression for `PaperLib.Analysis.PDE.dispersionP2`. -/
theorem dispersionP2_eq_neg_trace (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) (kSq : ℝ) :
    dispersionP2 J d kSq = -(dispersionMatrix J d kSq).trace := by rfl

/-- At `kSq = 0`, `dispersionP2 J d 0 = -J.trace`. -/
@[simp, grind =]
theorem dispersionP2_zero (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) :
    dispersionP2 J d 0 = -J.trace := by
  rw [dispersionP2_eq_neg_trace, dispersionMatrix_zero]

/-- Linear coefficient `p₁(k²) = E₂(J - k² diag(d))` (order-`2` principal minor sum) of the
3-component dispersion characteristic polynomial. -/
def dispersionP1 (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) (kSq : ℝ) : ℝ :=
  (dispersionMatrix J d kSq).principalMinorSum 2

/-- Principal-minor expression for `PaperLib.Analysis.PDE.dispersionP1`. -/
theorem dispersionP1_eq_principalMinorSum (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ)
    (kSq : ℝ) :
    dispersionP1 J d kSq = (dispersionMatrix J d kSq).principalMinorSum 2 := by rfl

/-- At `kSq = 0`, `dispersionP1 J d 0 = J.principalMinorSum 2`. -/
@[simp, grind =]
theorem dispersionP1_zero (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) :
    dispersionP1 J d 0 = J.principalMinorSum 2 := by
  rw [dispersionP1_eq_principalMinorSum, dispersionMatrix_zero]

/-- Constant coefficient `p₀(k²) = -det(J - k² diag(d))` of the 3-component dispersion
characteristic polynomial. -/
def dispersionP0 (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) (kSq : ℝ) : ℝ :=
  -(dispersionMatrix J d kSq).det

/-- Determinant expression for `PaperLib.Analysis.PDE.dispersionP0`. -/
theorem dispersionP0_eq_neg_det (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) (kSq : ℝ) :
    dispersionP0 J d kSq = -(dispersionMatrix J d kSq).det := by rfl

/-- At `kSq = 0`, `dispersionP0 J d 0 = -J.det`. -/
@[simp, grind =]
theorem dispersionP0_zero (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) :
    dispersionP0 J d 0 = -J.det := by
  rw [dispersionP0_eq_neg_det, dispersionMatrix_zero]

/-- Explicit linear-in-`kSq` expansion of `dispersionP2 J d kSq`. -/
theorem dispersionP2_eq (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) (kSq : ℝ) :
    dispersionP2 J d kSq = (d 0 + d 1 + d 2) * kSq - J.trace := by
  rw [dispersionP2_eq_neg_trace, Matrix.trace_fin_three, Matrix.trace_fin_three]
  simp only [dispersionMatrix_apply, ↓reduceIte]
  ring

/-- Explicit quadratic-in-`kSq` expansion of `dispersionP1 J d kSq`. -/
theorem dispersionP1_eq (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) (kSq : ℝ) :
    dispersionP1 J d kSq =
      (d 0 * d 1 + d 0 * d 2 + d 1 * d 2) * kSq ^ 2 -
        ((d 1 + d 2) * J 0 0 + (d 0 + d 2) * J 1 1 + (d 0 + d 1) * J 2 2) * kSq +
        J.principalMinorSum 2 := by
  rw [dispersionP1_eq_principalMinorSum, Matrix.principalMinorSum_two_fin_three,
    Matrix.principalMinorSum_two_fin_three]
  simp only [dispersionMatrix_apply, Fin.isValue, ↓reduceIte,
    show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide, mul_zero, sub_zero]
  ring

/-- Explicit cubic-in-`kSq` expansion of `dispersionP0 J d kSq`. -/
theorem dispersionP0_eq (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) (kSq : ℝ) :
    dispersionP0 J d kSq =
      (d 0 * d 1 * d 2) * kSq ^ 3 -
        (d 1 * d 2 * J 0 0 + d 0 * d 2 * J 1 1 + d 0 * d 1 * J 2 2) * kSq ^ 2 +
        (d 0 * (J 1 1 * J 2 2 - J 1 2 * J 2 1) +
          d 1 * (J 0 0 * J 2 2 - J 0 2 * J 2 0) +
          d 2 * (J 0 0 * J 1 1 - J 0 1 * J 1 0)) * kSq - J.det := by
  rw [dispersionP0_eq_neg_det, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [dispersionMatrix_apply, Fin.isValue, ↓reduceIte,
    show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide, mul_zero, sub_zero]
  ring

/-- **Exact dispersion characteristic polynomial**: `(dispersionMatrix J d kSq).charpoly` equals
`X ^ 3 + C (dispersionP2 J d kSq) * X ^ 2 + C (dispersionP1 J d kSq) * X +`
`C (dispersionP0 J d kSq)`. -/
theorem charpoly_dispersionMatrix (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) (kSq : ℝ) :
    (dispersionMatrix J d kSq).charpoly =
      X ^ 3 + C (dispersionP2 J d kSq) * X ^ 2 + C (dispersionP1 J d kSq) * X +
        C (dispersionP0 J d kSq) := by
  rw [Matrix.charpoly_fin_three, dispersionP2_eq_neg_trace, dispersionP1_eq_principalMinorSum,
    dispersionP0_eq_neg_det, map_neg, map_neg]
  ring

/-- Real evaluation of the dispersion characteristic polynomial at `lam : ℝ`. -/
theorem eval_charpoly_dispersionMatrix (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ)
    (kSq lam : ℝ) :
    (dispersionMatrix J d kSq).charpoly.eval lam =
      lam ^ 3 + dispersionP2 J d kSq * lam ^ 2 + dispersionP1 J d kSq * lam +
        dispersionP0 J d kSq := by
  rw [charpoly_dispersionMatrix]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]

/-- **Mode-wise Routh-Hurwitz criterion**: `dispersionMatrix J d kSq` is Hurwitz stable if and only
if `p₂(k²) > 0`, `p₁(k²) > 0`, `p₀(k²) > 0`, and `p₀(k²) < p₁(k²) * p₂(k²)`. -/
theorem isHurwitzStable_dispersionMatrix_iff (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ)
    (kSq : ℝ) :
    (dispersionMatrix J d kSq).IsHurwitzStable ↔
      0 < dispersionP2 J d kSq ∧ 0 < dispersionP1 J d kSq ∧ 0 < dispersionP0 J d kSq ∧
        dispersionP0 J d kSq < dispersionP1 J d kSq * dispersionP2 J d kSq := by
  rw [Matrix.isHurwitzStable_fin_three_iff_charpoly, ← dispersionP2_eq_neg_trace,
    ← dispersionP1_eq_principalMinorSum, ← dispersionP0_eq_neg_det, mul_comm (dispersionP2 J d kSq)]

/-- **Mode-wise instability characterization**: `dispersionMatrix J d kSq` fails to be Hurwitz
stable if and only if at least one of the four dispersion Routh-Hurwitz inequalities fails. -/
theorem not_isHurwitzStable_dispersionMatrix_iff (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ)
    (kSq : ℝ) :
    ¬ (dispersionMatrix J d kSq).IsHurwitzStable ↔
      ¬ (0 < dispersionP2 J d kSq ∧ 0 < dispersionP1 J d kSq ∧ 0 < dispersionP0 J d kSq ∧
        dispersionP0 J d kSq < dispersionP1 J d kSq * dispersionP2 J d kSq) :=
  not_congr (isHurwitzStable_dispersionMatrix_iff J d kSq)

/-- **Homogeneous Hurwitz stability in dispersion notation**: `J` is Hurwitz stable if and only if
`p₂(0) > 0`, `p₀(0) > 0`, and `p₀(0) < p₁(0) * p₂(0)`. -/
theorem isHurwitzStable_iff_dispersion (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) :
    J.IsHurwitzStable ↔
      0 < dispersionP2 J d 0 ∧ 0 < dispersionP0 J d 0 ∧
        dispersionP0 J d 0 < dispersionP1 J d 0 * dispersionP2 J d 0 := by
  conv_lhs => rw [← dispersionMatrix_zero J d]
  rw [isHurwitzStable_dispersionMatrix_iff]
  exact ⟨fun ⟨h2, _, h0, hp⟩ ↦ ⟨h2, h0, hp⟩, fun ⟨h2, h0, hp⟩ ↦ ⟨h2, by nlinarith, h0, hp⟩⟩

/-- For a Hurwitz-stable `3 × 3` reaction Jacobian `J` and nonnegative diffusivities `d`, the
quadratic dispersion coefficient `dispersionP2 J d kSq` is strictly positive for all `kSq ≥ 0`. -/
theorem dispersionP2_pos_of_isHurwitzStable {J : Matrix (Fin 3) (Fin 3) ℝ} {d : Fin 3 → ℝ}
    {kSq : ℝ} (hJ : J.IsHurwitzStable) (hd : ∀ i, 0 ≤ d i) (hk : 0 ≤ kSq) :
    0 < dispersionP2 J d kSq := by
  rw [dispersionP2_eq]
  have htr : J.trace < 0 := hJ.trace_neg
  have hsum : 0 ≤ (d 0 + d 1 + d 2) * kSq := mul_nonneg (by linarith [hd 0, hd 1, hd 2]) hk
  linarith

/-- For a Hurwitz-stable `3 × 3` reaction Jacobian `J`, equal nonnegative diffusivities `D ≥ 0`
keep `dispersionP0 J (fun _ ↦ D) kSq` strictly positive for all `kSq ≥ 0`. -/
theorem dispersionP0_const_pos {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHurwitzStable)
    {D kSq : ℝ} (hD : 0 ≤ D) (hk : 0 ≤ kSq) :
    0 < dispersionP0 J (fun _ ↦ D) kSq :=
  ((isHurwitzStable_dispersionMatrix_iff J (fun _ ↦ D) kSq).mp
    (isHurwitzStable_dispersionMatrix_const hJ hD hk)).2.2.1

/-- **Real positive eigenvalue and eigenvector from `p₀(k²) < 0`**: whenever
`dispersionP0 J d kSq < 0`, the dispersion matrix admits a strictly positive real eigenvalue
`lam > 0` and a nonzero real eigenvector `ξ ≠ 0`. -/
theorem exists_pos_eigenvalue_of_dispersionP0_neg {J : Matrix (Fin 3) (Fin 3) ℝ} {d : Fin 3 → ℝ}
    {kSq : ℝ} (hp0 : dispersionP0 J d kSq < 0) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ ξ : Fin 3 → ℝ, ξ ≠ 0 ∧ dispersionMatrix J d kSq *ᵥ ξ = lam • ξ := by
  let M := dispersionMatrix J d kSq
  let p2 := dispersionP2 J d kSq
  let p1 := dispersionP1 J d kSq
  let p0 := dispersionP0 J d kSq
  let R : ℝ := 1 + |p2| + |p1| + |p0|
  have hR1 : 1 ≤ R := by
    have : 0 ≤ |p2| + |p1| + |p0| := by positivity
    linarith
  have hR0 : 0 ≤ R := by linarith
  let q : ℝ → ℝ := fun x ↦ x ^ 3 + p2 * x ^ 2 + p1 * x + p0
  have hq_eq (x : ℝ) : M.charpoly.eval x = q x := eval_charpoly_dispersionMatrix J d kSq x
  have hq0 : q 0 = p0 := by simp [q]
  have hqR_ge : 1 ≤ q R := by
    dsimp [q]
    have hp2 : -|p2| ≤ p2 := neg_abs_le p2
    have hp1 : -|p1| ≤ p1 := neg_abs_le p1
    have hp0_abs : -|p0| ≤ p0 := neg_abs_le p0
    have h1 : |p2| * R ^ 2 + |p1| * R + |p0| + 1 ≤ R ^ 3 := by
      have hsq : (|p1| + |p0| + 1) * R ≤ R ^ 2 := by
        nlinarith [abs_nonneg p2, abs_nonneg p1, abs_nonneg p0]
      have hlin : |p1| * R + |p0| + 1 ≤ (|p1| + |p0| + 1) * R := by
        nlinarith [abs_nonneg p0]
      have hcube : (|p2| + 1) * R ^ 2 ≤ R ^ 3 := by
        nlinarith [sq_nonneg R, abs_nonneg p1, abs_nonneg p0]
      nlinarith
    have h2 : -(|p2| * R ^ 2 + |p1| * R + |p0|) ≤ p2 * R ^ 2 + p1 * R + p0 := by
      nlinarith [sq_nonneg R, hR0]
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (q 0) (q R) := ⟨by linarith, by linarith⟩
  have hq_cont : Continuous q := by fun_prop
  obtain ⟨lam, hlam_mem, hlam_root⟩ :=
    intermediate_value_Icc hR0 hq_cont.continuousOn h0_mem
  have hlam_pos : 0 < lam := by
    refine lt_of_le_of_ne hlam_mem.1 fun hzero ↦ ?_
    rw [← hzero, hq0] at hlam_root
    linarith
  have hlam_char : M.charpoly.eval lam = 0 := by
    rw [hq_eq, hlam_root]
  have hdet0 : (Matrix.scalar (Fin 3) lam - M).det = 0 := by
    rwa [← Matrix.eval_charpoly]
  obtain ⟨ξ, hξ_ne, hξ_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have heig : M *ᵥ ξ = lam • ξ := by
    ext i
    have hcoord := congrFun hξ_ker i
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal,
      Pi.zero_apply] at hcoord
    rw [Pi.smul_apply, smul_eq_mul]
    linarith
  exact ⟨lam, hlam_pos, ξ, hξ_ne, heig⟩

/-- Any wavenumber squared with `dispersionP0 J d kSq < 0` yields a non-Hurwitz dispersion
matrix. -/
theorem not_isHurwitzStable_dispersionMatrix_of_dispersionP0_neg {J : Matrix (Fin 3) (Fin 3) ℝ}
    {d : Fin 3 → ℝ} {kSq : ℝ} (hp0 : dispersionP0 J d kSq < 0) :
    ¬ (dispersionMatrix J d kSq).IsHurwitzStable := by
  rw [not_isHurwitzStable_dispersionMatrix_iff]
  intro ⟨_, _, hpos, _⟩
  linarith

/-- **Growing cosine PDE mode from `p₀(k²) < 0`**: whenever `dispersionP0 J d (k ^ 2) < 0`,
there exist `lam > 0` and `ξ ≠ 0` such that `cosineModeAnsatz ξ lam k` solves the linearized
reaction-diffusion PDE. -/
theorem exists_growing_cosineModeAnsatz_of_dispersionP0_neg {J : Matrix (Fin 3) (Fin 3) ℝ}
    {d : Fin 3 → ℝ} {k : ℝ} (hp0 : dispersionP0 J d (k ^ 2) < 0) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ ξ : Fin 3 → ℝ, ξ ≠ 0 ∧
      IsLinearizedReactionDiffusionMode J d (cosineModeAnsatz ξ lam k) := by
  obtain ⟨lam, hlam, ξ, hξ, heig⟩ := exists_pos_eigenvalue_of_dispersionP0_neg hp0
  refine ⟨lam, hlam, ξ, hξ, ?_⟩
  rw [isLinearizedReactionDiffusionMode_cosineModeAnsatz_iff]
  simpa [dispersionMatrix_eq] using heig

/-- **Growing homogeneous Neumann mode on `(0, L)` from `p₀(kₙ²) < 0`**: for `L ≠ 0`, whenever
`dispersionP0 J d ((neumannWavenumber L n) ^ 2) < 0`, there exist `lam > 0` and `ξ ≠ 0` such that
`cosineModeAnsatz ξ lam (neumannWavenumber L n)` solves the linearized reaction-diffusion PDE and
satisfies homogeneous Neumann boundary conditions at `0` and `L`. -/
theorem exists_growing_neumann_cosineModeAnsatz_of_dispersionP0_neg {J : Matrix (Fin 3) (Fin 3) ℝ}
    {d : Fin 3 → ℝ} {L : ℝ} (hL : L ≠ 0) (n : ℕ)
    (hp0 : dispersionP0 J d ((neumannWavenumber L n) ^ 2) < 0) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ ξ : Fin 3 → ℝ, ξ ≠ 0 ∧
      IsLinearizedReactionDiffusionMode J d (cosineModeAnsatz ξ lam (neumannWavenumber L n)) ∧
      ∀ t i,
        deriv (fun y ↦ cosineModeAnsatz ξ lam (neumannWavenumber L n) y t i) 0 = 0 ∧
        deriv (fun y ↦ cosineModeAnsatz ξ lam (neumannWavenumber L n) y t i) L = 0 := by
  obtain ⟨lam, hlam, ξ, hξ, heig⟩ := exists_pos_eigenvalue_of_dispersionP0_neg hp0
  refine ⟨lam, hlam, ξ, hξ, ?_⟩
  rw [isLinearizedReactionDiffusionMode_neumann_cosineModeAnsatz_iff J d ξ lam hL n]
  simpa [dispersionMatrix_eq] using heig

end DispersionRelation

/-! ### 4. Critical Turing Wavenumber Minimization for General Positive Diffusivities -/

section CriticalWavenumber

/-- Turing discriminant `Λ(J, d) = c₂(J, d)² - 3 (d 0 * d 1 * d 2) c₁(J, d)` of the cubic
dispersion polynomial `s ↦ dispersionP0 J d s` for an arbitrary diffusivity profile
`d : Fin 3 → ℝ`. -/
def turingDiscriminant (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) : ℝ :=
  (d 1 * d 2 * J 0 0 + d 0 * d 2 * J 1 1 + d 0 * d 1 * J 2 2) ^ 2 -
    3 * (d 0 * d 1 * d 2) *
      (d 0 * (J 1 1 * J 2 2 - J 1 2 * J 2 1) +
        d 1 * (J 0 0 * J 2 2 - J 0 2 * J 2 0) +
        d 2 * (J 0 0 * J 1 1 - J 0 1 * J 1 0))

/-- Explicit formula for `PaperLib.Analysis.PDE.turingDiscriminant`. -/
theorem turingDiscriminant_eq (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) :
    turingDiscriminant J d =
      (d 1 * d 2 * J 0 0 + d 0 * d 2 * J 1 1 + d 0 * d 1 * J 2 2) ^ 2 -
        3 * (d 0 * d 1 * d 2) *
          (d 0 * (J 1 1 * J 2 2 - J 1 2 * J 2 1) +
            d 1 * (J 0 0 * J 2 2 - J 0 2 * J 2 0) +
            d 2 * (J 0 0 * J 1 1 - J 0 1 * J 1 0)) := by rfl

/-- Critical squared wavenumber `k_T²(J, d) = (c₂(J, d) + √Λ(J, d)) / (3 d₀ d₁ d₂)` minimizing
`dispersionP0 J d` on `[0, ∞)` in the Turing regime when `0 < d 0 * d 1 * d 2` (in particular, for
arbitrary positive diffusivities `∀ i, 0 < d i`). -/
def turingCriticalWaveSq (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) : ℝ :=
  (d 1 * d 2 * J 0 0 + d 0 * d 2 * J 1 1 + d 0 * d 1 * J 2 2 +
      Real.sqrt (turingDiscriminant J d)) /
    (3 * (d 0 * d 1 * d 2))

/-- Explicit formula for `PaperLib.Analysis.PDE.turingCriticalWaveSq`. -/
theorem turingCriticalWaveSq_eq (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) :
    turingCriticalWaveSq J d =
      (d 1 * d 2 * J 0 0 + d 0 * d 2 * J 1 1 + d 0 * d 1 * J 2 2 +
          Real.sqrt (turingDiscriminant J d)) /
        (3 * (d 0 * d 1 * d 2)) := by rfl

/-- Lower (local-maximum) critical squared wavenumber
`k_-²(J, d) = (c₂(J, d) - √Λ(J, d)) / (3 d₀ d₁ d₂)` of `s ↦ dispersionP0 J d s`. -/
def turingLowerCriticalWaveSq (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) : ℝ :=
  (d 1 * d 2 * J 0 0 + d 0 * d 2 * J 1 1 + d 0 * d 1 * J 2 2 -
      Real.sqrt (turingDiscriminant J d)) /
    (3 * (d 0 * d 1 * d 2))

/-- Explicit formula for `PaperLib.Analysis.PDE.turingLowerCriticalWaveSq`. -/
theorem turingLowerCriticalWaveSq_eq (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) :
    turingLowerCriticalWaveSq J d =
      (d 1 * d 2 * J 0 0 + d 0 * d 2 * J 1 1 + d 0 * d 1 * J 2 2 -
          Real.sqrt (turingDiscriminant J d)) /
        (3 * (d 0 * d 1 * d 2)) := by rfl

/-- When `0 < d 0 * d 1 * d 2`, the lower critical squared wavenumber is at most the upper
critical squared wavenumber `turingCriticalWaveSq J d`. -/
theorem turingLowerCriticalWaveSq_le_turingCriticalWaveSq {J : Matrix (Fin 3) (Fin 3) ℝ}
    {d : Fin 3 → ℝ} (hd : 0 < d 0 * d 1 * d 2) :
    turingLowerCriticalWaveSq J d ≤ turingCriticalWaveSq J d := by
  rw [turingLowerCriticalWaveSq_eq, turingCriticalWaveSq_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [Real.sqrt_nonneg (turingDiscriminant J d)]

private def critC3 (d : Fin 3 → ℝ) : ℝ :=
  d 0 * d 1 * d 2

private def critC2 (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) : ℝ :=
  d 1 * d 2 * J 0 0 + d 0 * d 2 * J 1 1 + d 0 * d 1 * J 2 2

private def critC1 (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) : ℝ :=
  d 0 * (J 1 1 * J 2 2 - J 1 2 * J 2 1) +
    d 1 * (J 0 0 * J 2 2 - J 0 2 * J 2 0) +
    d 2 * (J 0 0 * J 1 1 - J 0 1 * J 1 0)

private lemma dispersionP0_cubic (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) (s : ℝ) :
    dispersionP0 J d s = critC3 d * s ^ 3 - critC2 J d * s ^ 2 + critC1 J d * s - J.det :=
  dispersionP0_eq J d s

private lemma sqrt_turingDiscriminant_sq {J : Matrix (Fin 3) (Fin 3) ℝ} {d : Fin 3 → ℝ}
    (hΛ : 0 ≤ turingDiscriminant J d) :
    Real.sqrt (turingDiscriminant J d) ^ 2 =
      critC2 J d ^ 2 - 3 * critC3 d * critC1 J d := by
  rw [Real.sq_sqrt hΛ, turingDiscriminant_eq]
  rfl

/-- Derivative of `dispersionP0 J d` with respect to `s = k²`. -/
theorem hasDerivAt_dispersionP0 (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) (s : ℝ) :
    HasDerivAt (dispersionP0 J d)
      (3 * (d 0 * d 1 * d 2) * s ^ 2 -
        2 * (d 1 * d 2 * J 0 0 + d 0 * d 2 * J 1 1 + d 0 * d 1 * J 2 2) * s +
        (d 0 * (J 1 1 * J 2 2 - J 1 2 * J 2 1) +
          d 1 * (J 0 0 * J 2 2 - J 0 2 * J 2 0) +
          d 2 * (J 0 0 * J 1 1 - J 0 1 * J 1 0))) s := by
  have hfun :
      dispersionP0 J d =
        fun u : ℝ ↦ critC3 d * u ^ 3 - critC2 J d * u ^ 2 + critC1 J d * u - J.det :=
    funext fun u ↦ dispersionP0_cubic J d u
  rw [hfun]
  have h3 : HasDerivAt (fun u : ℝ ↦ critC3 d * u ^ 3) (critC3 d * (3 * s ^ 2)) s := by
    simpa using (hasDerivAt_pow 3 s).const_mul (critC3 d)
  have h2 : HasDerivAt (fun u : ℝ ↦ critC2 J d * u ^ 2) (critC2 J d * (2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_mul (critC2 J d)
  have h1 : HasDerivAt (fun u : ℝ ↦ critC1 J d * u) (critC1 J d) s := by
    simpa using (hasDerivAt_id s).const_mul (critC1 J d)
  refine (((h3.sub h2).add h1).sub_const J.det).congr_deriv ?_
  dsimp [critC3, critC2, critC1]
  ring

/-- Exact derivative formula for `dispersionP0 J d` at `s`. -/
theorem deriv_dispersionP0 (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) (s : ℝ) :
    deriv (dispersionP0 J d) s =
      3 * (d 0 * d 1 * d 2) * s ^ 2 -
        2 * (d 1 * d 2 * J 0 0 + d 0 * d 2 * J 1 1 + d 0 * d 1 * J 2 2) * s +
        (d 0 * (J 1 1 * J 2 2 - J 1 2 * J 2 1) +
          d 1 * (J 0 0 * J 2 2 - J 0 2 * J 2 0) +
          d 2 * (J 0 0 * J 1 1 - J 0 1 * J 1 0)) :=
  (hasDerivAt_dispersionP0 J d s).deriv

/-- When `d 0 * d 1 * d 2 ≠ 0` and `0 ≤ turingDiscriminant J d`, the derivative of
`dispersionP0 J d` vanishes at `turingCriticalWaveSq J d`. -/
theorem deriv_dispersionP0_turingCriticalWaveSq_eq_zero {J : Matrix (Fin 3) (Fin 3) ℝ}
    {d : Fin 3 → ℝ} (hd : d 0 * d 1 * d 2 ≠ 0) (hΛ : 0 ≤ turingDiscriminant J d) :
    deriv (dispersionP0 J d) (turingCriticalWaveSq J d) = 0 := by
  rw [deriv_dispersionP0, turingCriticalWaveSq_eq]
  change
    3 * critC3 d * ((critC2 J d + Real.sqrt (turingDiscriminant J d)) / (3 * critC3 d)) ^ 2 -
        2 * critC2 J d * ((critC2 J d + Real.sqrt (turingDiscriminant J d)) / (3 * critC3 d)) +
        critC1 J d = 0
  have hr2 := sqrt_turingDiscriminant_sq hΛ
  have hc3 : critC3 d ≠ 0 := hd
  field_simp [hc3]
  linear_combination (1 : ℝ) * hr2

private lemma cubic_diff_crit_pos {c3 c2 c1 p0 r s : ℝ} (hc3 : c3 ≠ 0)
    (hr2 : r ^ 2 = c2 ^ 2 - 3 * c3 * c1) :
    (c3 * s ^ 3 - c2 * s ^ 2 + c1 * s + p0) -
        (c3 * ((c2 + r) / (3 * c3)) ^ 3 - c2 * ((c2 + r) / (3 * c3)) ^ 2 +
          c1 * ((c2 + r) / (3 * c3)) + p0) =
      (s - (c2 + r) / (3 * c3)) ^ 2 * (c3 * (s - (c2 + r) / (3 * c3)) + r) := by
  have hc1 : c1 = (c2 ^ 2 - r ^ 2) / (3 * c3) := by
    apply eq_div_of_mul_eq (mul_ne_zero three_ne_zero hc3)
    linarith
  rw [hc1]
  field_simp [hc3]
  ring

private lemma cubic_diff_zero_small {c3 c2 c1 p0 r s : ℝ} (hc3 : c3 ≠ 0)
    (hr2 : r ^ 2 = c2 ^ 2 - 3 * c3 * c1) :
    (c3 * s ^ 3 - c2 * s ^ 2 + c1 * s + p0) - p0 =
      s * (c3 * ((s - (3 / 2 : ℝ) * ((c2 - r) / (3 * c3))) ^ 2 +
          (3 / 4 : ℝ) * ((c2 - r) / (3 * c3)) ^ 2) +
        r * (2 * ((c2 - r) / (3 * c3)) - s)) := by
  have hc1 : c1 = (c2 ^ 2 - r ^ 2) / (3 * c3) := by
    apply eq_div_of_mul_eq (mul_ne_zero three_ne_zero hc3)
    linarith
  rw [hc1]
  field_simp [hc3]
  ring

/-- Above `turingLowerCriticalWaveSq J d`, `dispersionP0 J d` is globally bounded below by its
value at `turingCriticalWaveSq J d`. -/
theorem dispersionP0_turingCriticalWaveSq_le_of_le {J : Matrix (Fin 3) (Fin 3) ℝ}
    {d : Fin 3 → ℝ} {s : ℝ} (hd : 0 < d 0 * d 1 * d 2) (hΛ : 0 ≤ turingDiscriminant J d)
    (hs : turingLowerCriticalWaveSq J d ≤ s) :
    dispersionP0 J d (turingCriticalWaveSq J d) ≤ dispersionP0 J d s := by
  rw [dispersionP0_cubic, dispersionP0_cubic, turingCriticalWaveSq_eq]
  set r : ℝ := Real.sqrt (turingDiscriminant J d)
  have hc3_pos : 0 < critC3 d := hd
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hdiff := cubic_diff_crit_pos (p0 := -J.det) (s := s) hc3_pos.ne'
    (sqrt_turingDiscriminant_sq hΛ)
  have hlin_id :
      3 * (critC3 d * (s - (critC2 J d + r) / (3 * critC3 d)) + r) =
        3 * critC3 d * (s - (critC2 J d - r) / (3 * critC3 d)) + r := by
    field_simp [hc3_pos.ne']
    ring
  have hs' : (critC2 J d - r) / (3 * critC3 d) ≤ s := hs
  have hfac_nn : 0 ≤ critC3 d * (s - (critC2 J d + r) / (3 * critC3 d)) + r := by
    have h1 : 0 ≤ 3 * critC3 d * (s - (critC2 J d - r) / (3 * critC3 d)) + r := by
      have : 0 ≤ s - (critC2 J d - r) / (3 * critC3 d) := sub_nonneg.mpr hs'
      nlinarith
    linarith [hlin_id]
  have hdiff_nn :
      0 ≤ (s - (critC2 J d + r) / (3 * critC3 d)) ^ 2 *
        (critC3 d * (s - (critC2 J d + r) / (3 * critC3 d)) + r) :=
    mul_nonneg (sq_nonneg _) hfac_nn
  change (critC3 d * ((critC2 J d + r) / (3 * critC3 d)) ^ 3 -
        critC2 J d * ((critC2 J d + r) / (3 * critC3 d)) ^ 2 +
        critC1 J d * ((critC2 J d + r) / (3 * critC3 d)) + -J.det) ≤
      (critC3 d * s ^ 3 - critC2 J d * s ^ 2 + critC1 J d * s + -J.det)
  linarith [hdiff]

/-- On `[0, turingLowerCriticalWaveSq J d]`, `dispersionP0 J d` is bounded below by its value
at `0`. -/
theorem dispersionP0_zero_le_of_le_turingLowerCriticalWaveSq {J : Matrix (Fin 3) (Fin 3) ℝ}
    {d : Fin 3 → ℝ} {s : ℝ} (hd : 0 < d 0 * d 1 * d 2) (hΛ : 0 ≤ turingDiscriminant J d)
    (hs0 : 0 ≤ s) (hs : s ≤ turingLowerCriticalWaveSq J d) :
    dispersionP0 J d 0 ≤ dispersionP0 J d s := by
  conv_lhs => rw [dispersionP0_zero]
  conv_rhs => rw [dispersionP0_cubic]
  set r : ℝ := Real.sqrt (turingDiscriminant J d)
  have hc3_pos : 0 < critC3 d := hd
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hdiff := cubic_diff_zero_small (p0 := -J.det) (s := s) hc3_pos.ne'
    (sqrt_turingDiscriminant_sq hΛ)
  have hs' : s ≤ (critC2 J d - r) / (3 * critC3 d) := hs
  have hsMinus_nn : 0 ≤ (critC2 J d - r) / (3 * critC3 d) := le_trans hs0 hs'
  have hquad_nn :
      0 ≤ critC3 d * ((s - (3 / 2 : ℝ) * ((critC2 J d - r) / (3 * critC3 d))) ^ 2 +
        (3 / 4 : ℝ) * ((critC2 J d - r) / (3 * critC3 d)) ^ 2) := by
    positivity
  have hrem_nn : 0 ≤ r * (2 * ((critC2 J d - r) / (3 * critC3 d)) - s) :=
    mul_nonneg hr_nn (by linarith)
  have hprod_nn :
      0 ≤ s * (critC3 d * ((s - (3 / 2 : ℝ) * ((critC2 J d - r) / (3 * critC3 d))) ^ 2 +
          (3 / 4 : ℝ) * ((critC2 J d - r) / (3 * critC3 d)) ^ 2) +
        r * (2 * ((critC2 J d - r) / (3 * critC3 d)) - s)) :=
    mul_nonneg hs0 (add_nonneg hquad_nn hrem_nn)
  change -J.det ≤ critC3 d * s ^ 3 - critC2 J d * s ^ 2 + critC1 J d * s + -J.det
  linarith [hdiff]

/-- Global minimization on `[0, ∞)` at `turingCriticalWaveSq J d`: whenever `0 < d 0 * d 1 * d 2`,
`0 ≤ Λ`, and `p₀(k_T²) ≤ p₀(0)`, `turingCriticalWaveSq J d` minimizes `dispersionP0 J d` over
`Set.Ici 0`. -/
theorem isMinOn_dispersionP0_turingCriticalWaveSq {J : Matrix (Fin 3) (Fin 3) ℝ} {d : Fin 3 → ℝ}
    (hd : 0 < d 0 * d 1 * d 2) (hΛ : 0 ≤ turingDiscriminant J d)
    (hle : dispersionP0 J d (turingCriticalWaveSq J d) ≤ dispersionP0 J d 0) :
    IsMinOn (dispersionP0 J d) (Set.Ici 0) (turingCriticalWaveSq J d) := by
  intro s (hs : 0 ≤ s)
  by_cases hge : turingLowerCriticalWaveSq J d ≤ s
  · exact dispersionP0_turingCriticalWaveSq_le_of_le hd hΛ hge
  · have hlt : s ≤ turingLowerCriticalWaveSq J d := (not_le.mp hge).le
    exact le_trans hle (dispersionP0_zero_le_of_le_turingLowerCriticalWaveSq hd hΛ hs hlt)

/-- **Exact characterization of Turing instability (`p₀ < 0`) for general positive diffusivities**:
assuming `0 < d 0 * d 1 * d 2` (in particular, `∀ i, 0 < d i`) and `0 < p₀(0)`, there exists
`s ≥ 0` with `dispersionP0 J d s < 0` if and only if `0 ≤ turingDiscriminant J d`,
`0 < turingCriticalWaveSq J d`, and `dispersionP0 J d (turingCriticalWaveSq J d) < 0`. -/
theorem exists_dispersionP0_neg_iff {J : Matrix (Fin 3) (Fin 3) ℝ} {d : Fin 3 → ℝ}
    (hd : 0 < d 0 * d 1 * d 2) (hp0 : 0 < dispersionP0 J d 0) :
    (∃ s ≥ 0, dispersionP0 J d s < 0) ↔
      0 ≤ turingDiscriminant J d ∧ 0 < turingCriticalWaveSq J d ∧
        dispersionP0 J d (turingCriticalWaveSq J d) < 0 := by
  have hc3_pos : 0 < critC3 d := hd
  constructor
  · rintro ⟨s, hs0, hsneg⟩
    have hΛ : 0 ≤ turingDiscriminant J d := by
      by_contra hΛ_neg
      push Not at hΛ_neg
      rw [dispersionP0_cubic] at hsneg
      rw [dispersionP0_zero] at hp0
      have hrem : 0 < 3 * critC3 d * critC1 J d - critC2 J d ^ 2 := by
        have hsub : turingDiscriminant J d = critC2 J d ^ 2 - 3 * critC3 d * critC1 J d := by
          rw [turingDiscriminant_eq]; rfl
        linarith
      have hquad_id :
          12 * critC3 d * (critC3 d * s ^ 2 - critC2 J d * s + critC1 J d) =
            3 * (2 * critC3 d * s - critC2 J d) ^ 2 + critC2 J d ^ 2 +
              4 * (3 * critC3 d * critC1 J d - critC2 J d ^ 2) := by
        ring
      have hquad_pos : 0 ≤ critC3 d * s ^ 2 - critC2 J d * s + critC1 J d := by
        have hpos : 0 < 12 * critC3 d * (critC3 d * s ^ 2 - critC2 J d * s + critC1 J d) := by
          rw [hquad_id]
          positivity
        nlinarith
      have hle : 0 ≤ s * (critC3 d * s ^ 2 - critC2 J d * s + critC1 J d) :=
        mul_nonneg hs0 hquad_pos
      linarith
    have hkT_pos : 0 < turingCriticalWaveSq J d := by
      by_contra hkT_le
      push Not at hkT_le
      rw [turingCriticalWaveSq_eq] at hkT_le
      set r : ℝ := Real.sqrt (turingDiscriminant J d)
      have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
      have hc2r : critC2 J d + r ≤ 0 := by
        have hkT' : (critC2 J d + r) / (3 * critC3 d) ≤ 0 := hkT_le
        by_contra hpos
        push Not at hpos
        have hdiv : 0 < (critC2 J d + r) / (3 * critC3 d) := div_pos hpos (by positivity)
        linarith
      have hc2_neg : -critC2 J d ≥ r := by linarith
      have hc2_nonpos : critC2 J d ≤ 0 := by linarith
      have hr2 := sqrt_turingDiscriminant_sq hΛ
      have hc1_nn : 0 ≤ critC1 J d := by
        have hsq : r ^ 2 ≤ (-critC2 J d) ^ 2 := sq_le_sq' (by linarith) hc2_neg
        have hprod : 0 ≤ 3 * critC3 d * critC1 J d := by linarith
        nlinarith
      rw [dispersionP0_cubic] at hsneg
      rw [dispersionP0_zero] at hp0
      nlinarith [pow_nonneg hs0 3, sq_nonneg s]
    have hp0_kT : dispersionP0 J d (turingCriticalWaveSq J d) < 0 := by
      by_contra hkT_nn
      push Not at hkT_nn
      by_cases hge : turingLowerCriticalWaveSq J d ≤ s
      · linarith [dispersionP0_turingCriticalWaveSq_le_of_le hd hΛ hge]
      · have hlt : s ≤ turingLowerCriticalWaveSq J d := (not_le.mp hge).le
        linarith [dispersionP0_zero_le_of_le_turingLowerCriticalWaveSq hd hΛ hs0 hlt]
    exact ⟨hΛ, hkT_pos, hp0_kT⟩
  · rintro ⟨_, hkT_pos, hp0_kT⟩
    exact ⟨turingCriticalWaveSq J d, hkT_pos.le, hp0_kT⟩

/-- When `0 < d 0 * d 1 * d 2`, `0 < p₀(0)`, and `∃ s ≥ 0, p₀(s) < 0`, the critical wavenumber
squared `turingCriticalWaveSq J d` is positive, realizes `p₀ < 0`, and globally minimizes
`dispersionP0 J d` on `Set.Ici 0`. -/
theorem isMinOn_dispersionP0_of_exists_neg {J : Matrix (Fin 3) (Fin 3) ℝ} {d : Fin 3 → ℝ}
    (hd : 0 < d 0 * d 1 * d 2) (hp0 : 0 < dispersionP0 J d 0)
    (hex : ∃ s ≥ 0, dispersionP0 J d s < 0) :
    0 ≤ turingDiscriminant J d ∧ 0 < turingCriticalWaveSq J d ∧
      dispersionP0 J d (turingCriticalWaveSq J d) < 0 ∧
      IsMinOn (dispersionP0 J d) (Set.Ici 0) (turingCriticalWaveSq J d) := by
  obtain ⟨hΛ, hkT, hp0_kT⟩ := (exists_dispersionP0_neg_iff hd hp0).mp hex
  refine ⟨hΛ, hkT, hp0_kT, isMinOn_dispersionP0_turingCriticalWaveSq hd hΛ ?_⟩
  linarith

/-- **Threshold nonnegativity theorem (`p₀(k_T²) = 0`)**: if `0 < d 0 * d 1 * d 2`, `0 < p₀(0)`,
`0 ≤ Λ`, `0 ≤ k_T²`, and `dispersionP0 J d (turingCriticalWaveSq J d) = 0`, then
`turingCriticalWaveSq J d ∈ Set.Ici 0` minimizes `dispersionP0 J d` on `Set.Ici 0` and
`0 ≤ dispersionP0 J d s` holds for all `s ≥ 0`. -/
theorem dispersionP0_nonneg_of_threshold {J : Matrix (Fin 3) (Fin 3) ℝ} {d : Fin 3 → ℝ}
    (hd : 0 < d 0 * d 1 * d 2) (hp0 : 0 < dispersionP0 J d 0)
    (hΛ : 0 ≤ turingDiscriminant J d) (hkT : 0 ≤ turingCriticalWaveSq J d)
    (hzero : dispersionP0 J d (turingCriticalWaveSq J d) = 0) :
    turingCriticalWaveSq J d ∈ Set.Ici 0 ∧
      IsMinOn (dispersionP0 J d) (Set.Ici 0) (turingCriticalWaveSq J d) ∧
      ∀ s ≥ 0, 0 ≤ dispersionP0 J d s := by
  have hmin := isMinOn_dispersionP0_turingCriticalWaveSq hd hΛ (by linarith)
  refine ⟨hkT, hmin, fun s hs ↦ ?_⟩
  have hle : dispersionP0 J d (turingCriticalWaveSq J d) ≤ dispersionP0 J d s := hmin hs
  linarith

/-- **Minimization nonnegativity corollary**: if `turingCriticalWaveSq J d` minimizes
`dispersionP0 J d` on `Set.Ici 0` with nonnegative minimum value, then `0 ≤ dispersionP0 J d s`
for all `s ≥ 0`. -/
theorem dispersionP0_nonneg_of_isMinOn {J : Matrix (Fin 3) (Fin 3) ℝ} {d : Fin 3 → ℝ}
    (hmin : IsMinOn (dispersionP0 J d) (Set.Ici 0) (turingCriticalWaveSq J d))
    (hnn : 0 ≤ dispersionP0 J d (turingCriticalWaveSq J d)) :
    ∀ s ≥ 0, 0 ≤ dispersionP0 J d s :=
  fun _ hs ↦ le_trans hnn (hmin hs)

/-- **Large-domain Neumann Turing instability**: whenever `dispersionP0 J d s₀ < 0` for some
`s₀ > 0`, for every sufficiently large domain length `L ≥ L₀` there exists a nontrivial spatial
Fourier mode `n ≥ 1` with `dispersionP0 J d ((neumannWavenumber L n) ^ 2) < 0` and a growing
solution `cosineModeAnsatz ξ lam (neumannWavenumber L n)` (`0 < lam`, `ξ ≠ 0`) satisfying
homogeneous Neumann boundary conditions at `0` and `L`. -/
theorem exists_neumann_turingInstability_of_dispersionP0_neg {J : Matrix (Fin 3) (Fin 3) ℝ}
    {d : Fin 3 → ℝ} {s₀ : ℝ} (hs₀ : 0 < s₀) (hp0 : dispersionP0 J d s₀ < 0) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      ∃ n : ℕ, 1 ≤ n ∧ dispersionP0 J d ((neumannWavenumber L n) ^ 2) < 0 ∧
        (∃ lam : ℝ, 0 < lam ∧ ∃ ξ : Fin 3 → ℝ, ξ ≠ 0 ∧
          IsLinearizedReactionDiffusionMode J d (cosineModeAnsatz ξ lam (neumannWavenumber L n)) ∧
          ∀ t i,
            deriv (fun y ↦ cosineModeAnsatz ξ lam (neumannWavenumber L n) y t i) 0 = 0 ∧
            deriv (fun y ↦ cosineModeAnsatz ξ lam (neumannWavenumber L n) y t i) L = 0) := by
  let k₀ : ℝ := Real.sqrt s₀
  have hk₀_pos : 0 < k₀ := Real.sqrt_pos.mpr hs₀
  have hk₀_sq : k₀ ^ 2 = s₀ := Real.sq_sqrt hs₀.le
  have hcont : Continuous fun k : ℝ ↦ dispersionP0 J d (k ^ 2) := by
    have hfun :
        (fun k : ℝ ↦ dispersionP0 J d (k ^ 2)) =
          fun k : ℝ ↦
            (d 0 * d 1 * d 2) * (k ^ 2) ^ 3 -
              (d 1 * d 2 * J 0 0 + d 0 * d 2 * J 1 1 + d 0 * d 1 * J 2 2) * (k ^ 2) ^ 2 +
              (d 0 * (J 1 1 * J 2 2 - J 1 2 * J 2 1) +
                d 1 * (J 0 0 * J 2 2 - J 0 2 * J 2 0) +
                d 2 * (J 0 0 * J 1 1 - J 0 1 * J 1 0)) * (k ^ 2) - J.det :=
      funext fun k ↦ dispersionP0_eq J d (k ^ 2)
    rw [hfun]
    fun_prop
  have hev : ∀ᶠ k in 𝓝 k₀, dispersionP0 J d (k ^ 2) < 0 :=
    hcont.continuousAt.eventually (isOpen_Iio.mem_nhds (by simpa [hk₀_sq] using hp0))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let L₀ : ℝ := max (2 * Real.pi / k₀) (2 * Real.pi / δ)
  have hL₀_pos : 0 < L₀ := lt_max_of_lt_left (by positivity)
  refine ⟨L₀, hL₀_pos, fun L hL ↦ ?_⟩
  have hL_pos : 0 < L := lt_of_lt_of_le hL₀_pos hL
  have hL_k₀ : 2 * Real.pi / k₀ ≤ L := le_trans (le_max_left _ _) hL
  have hL_δ : 2 * Real.pi / δ ≤ L := le_trans (le_max_right _ _) hL
  let n : ℕ := Nat.floor (k₀ * L / Real.pi)
  have hdiv_ge : (2 : ℝ) ≤ k₀ * L / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    have h1 := (div_le_iff₀ hk₀_pos).mp hL_k₀
    linarith
  have hfloor_lt : k₀ * L / Real.pi < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hfloor_le : (n : ℝ) ≤ k₀ * L / Real.pi := Nat.floor_le (by linarith)
  have hn1_real : (1 : ℝ) < (n : ℝ) := by linarith
  have hn1 : 1 ≤ n := by
    have : (1 : ℕ) < n := by exact_mod_cast hn1_real
    exact this.le
  have hkn_le : neumannWavenumber L n ≤ k₀ := by
    rw [neumannWavenumber_apply, div_le_iff₀ hL_pos]
    exact (le_div_iff₀ Real.pi_pos).mp hfloor_le
  have hkn_gt : k₀ - Real.pi / L < neumannWavenumber L n := by
    rw [neumannWavenumber_apply]
    have h1 : k₀ * L - Real.pi < (n : ℝ) * Real.pi := by
      have hlt := (div_lt_iff₀ Real.pi_pos).mp hfloor_lt
      linarith
    have h2 : (k₀ - Real.pi / L) * L < (n : ℝ) * Real.pi := by
      have heq : (k₀ - Real.pi / L) * L = k₀ * L - Real.pi := by
        field_simp [hL_pos.ne']
      linarith
    exact (lt_div_iff₀ hL_pos).mpr h2
  have hdist : dist (neumannWavenumber L n) k₀ < δ := by
    rw [Real.dist_eq, abs_lt]
    have hpi_lt : Real.pi / L < δ := by
      rw [div_lt_iff₀ hL_pos]
      have h2pi := (div_le_iff₀ hδ_pos).mp hL_δ
      linarith [Real.pi_pos]
    exact ⟨by linarith, by linarith⟩
  have hneg_n : dispersionP0 J d ((neumannWavenumber L n) ^ 2) < 0 := hδ hdist
  exact ⟨n, hn1, hneg_n,
    exists_growing_neumann_cosineModeAnsatz_of_dispersionP0_neg hL_pos.ne' n hneg_n⟩

end CriticalWavenumber

/-! ### 5. Non-Vacuity and Regularity Sharpness Examples -/

section Examples

-- Non-vacuity check with three distinct positive diffusivities `d = ![1, 2, 10]`: a coupled
-- Hurwitz-stable `3 × 3` Jacobian stays stable under equal diffusion yet develops a Turing
-- instability with global minimum at `turingCriticalWaveSq J d`.
example :
    ∃ (J : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
      (∀ i, 0 < d i) ∧ d 0 ≠ d 1 ∧ d 1 ≠ d 2 ∧ J.IsHurwitzStable ∧
      (∀ s ≥ 0, 0 < dispersionP0 J (fun _ ↦ 1) s) ∧
      0 ≤ turingDiscriminant J d ∧
      0 < turingCriticalWaveSq J d ∧
      dispersionP0 J d (turingCriticalWaveSq J d) < 0 ∧
      IsMinOn (dispersionP0 J d) (Set.Ici 0) (turingCriticalWaveSq J d) := by
  let J : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, 1, -2], ![4, 1, -4], ![4, 2, -4]]
  let d : Fin 3 → ℝ := ![1, 2, 10]
  have hd_pos : ∀ i : Fin 3, 0 < d i := by
    intro i; fin_cases i <;> norm_num [d]
  have hd_prod : 0 < d 0 * d 1 * d 2 := by norm_num [d]
  have hJ_tr : J.trace = -2 := by rw [Matrix.trace_fin_three]; norm_num [J]
  have hJ_m2 : J.principalMinorSum 2 = 5 := by
    rw [Matrix.principalMinorSum_two_fin_three]; norm_num [J]
  have hJ_det : J.det = -4 := by rw [Matrix.det_fin_three]; norm_num [J]
  have hJ_stab : J.IsHurwitzStable := by
    rw [isHurwitzStable_iff_dispersion (d := d), dispersionP2_zero, dispersionP1_zero,
      dispersionP0_zero, hJ_tr, hJ_m2, hJ_det]
    norm_num
  have hp0_0 : 0 < dispersionP0 J d 0 := by
    rw [dispersionP0_zero, hJ_det]; norm_num
  have hp0_1 : dispersionP0 J d 1 < 0 := by
    rw [dispersionP0_eq, hJ_det]; norm_num [J, d]
  obtain ⟨hΛ, hkT, hp0_kT, hmin⟩ :=
    isMinOn_dispersionP0_of_exists_neg hd_prod hp0_0 ⟨1, by norm_num, hp0_1⟩
  exact ⟨J, d, hd_pos, by norm_num [d], by norm_num [d], hJ_stab,
    fun s hs ↦ dispersionP0_const_pos hJ_stab zero_le_one hs, hΛ, hkT, hp0_kT, hmin⟩

-- Sharpness check: spatial `C^2` regularity in `IsLinearizedReactionDiffusionMode` rejects
-- spatially discontinuous functions even when `∂_t Z = 0 = J Z`.
example :
    ¬ IsLinearizedReactionDiffusionMode (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1)
        (fun x _ _ ↦ if x = 0 then (1 : ℝ) else 0) := by
  intro h
  have hcont : Continuous (fun y : ℝ ↦ if y = 0 then (1 : ℝ) else 0) :=
    (h.1 0 0).continuous
  have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim :
      Tendsto (fun n : ℕ ↦ if (1 : ℝ) / ((n : ℝ) + 1) = 0 then (1 : ℝ) else 0) atTop
        (𝓝 (if (0 : ℝ) = 0 then 1 else 0)) :=
    hcont.continuousAt.tendsto.comp hseq
  have hzero : (fun n : ℕ ↦ if (1 : ℝ) / ((n : ℝ) + 1) = 0 then (1 : ℝ) else 0) = fun _ ↦ 0 := by
    ext n
    have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    rw [ite_eq_right hpos.ne']
  rw [hzero] at hlim
  have heq : (0 : ℝ) = (if (0 : ℝ) = 0 then 1 else 0) :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at heq

end Examples

end PaperLib.Analysis.PDE

end
