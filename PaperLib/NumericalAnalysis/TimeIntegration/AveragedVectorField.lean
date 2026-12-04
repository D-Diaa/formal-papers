/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Quadrature.Simpson
public import PaperLib.NumericalAnalysis.TimeIntegration.Collocation

/-!
# Averaged Vector Field (AVF) Method, Energy Preservation, and Quadrature Exactness

Geometric numerical integration theory for the Averaged Vector Field (AVF) method on real normed
and inner product spaces: core step definitions, time-symmetry, affine equivariance, exact
Hamiltonian conservation for constant skew-adjoint operators and skew-symmetric matrices,
closed-form chord monomial integrals, Simpson quadrature exactness along cubic chords, and
concrete examples and counterexamples (quartic oscillator, implicit midpoint energy drift, and
non-constant skew-matrix counterexample).

## Main definitions

- `PaperLib.NumericalAnalysis.avfMap`: the averaged vector field map
  `∫ ξ in (0 : ℝ)..1, f ((1 - ξ) • x + ξ • x')` along the chord from `x` to `x'`.
- `PaperLib.NumericalAnalysis.IsAVFStep`: the AVF step relation `x' = x + h • avfMap f x x'`.
- `PaperLib.NumericalAnalysis.quarticOscillatorHamiltonian`,
  `PaperLib.NumericalAnalysis.quarticOscillatorField`: planar quartic oscillator Hamiltonian and
  vector field.
- `PaperLib.NumericalAnalysis.nonConstantSkewHamiltonian`,
  `PaperLib.NumericalAnalysis.nonConstantSkewMatrix`,
  `PaperLib.NumericalAnalysis.nonConstantSkewField`: planar counterexample with a state-dependent
  skew-symmetric structure matrix.

## Main results

- Core AVF properties, time-symmetry, and affine equivariance:
  `PaperLib.NumericalAnalysis.avfMap_self`, `PaperLib.NumericalAnalysis.avfMap_pi_apply`,
  `PaperLib.NumericalAnalysis.isAVFStep_zero`, `PaperLib.NumericalAnalysis.isAVFStep_iff_div`,
  `PaperLib.NumericalAnalysis.avfMap_comm`, `PaperLib.NumericalAnalysis.isAVFStep_swap_iff`,
  `PaperLib.NumericalAnalysis.exists_isAVFStep_and_not`,
  `PaperLib.NumericalAnalysis.avfMap_comp_affine`,
  `PaperLib.NumericalAnalysis.IsAVFStep.map_affine`.
- Exact Hamiltonian energy conservation:
  `PaperLib.NumericalAnalysis.IsAVFStep.inner_hamiltonian_eq`,
  `PaperLib.NumericalAnalysis.IsAVFStep.inner_hamiltonian_eq_of_continuous`,
  `PaperLib.NumericalAnalysis.IsAVFStep.matrix_hamiltonian_eq`.
- Chord monomial integrals and Simpson exactness:
  `PaperLib.NumericalAnalysis.integral_one_sub_pow_mul_pow`,
  `PaperLib.NumericalAnalysis.integral_chord_pow`,
  `PaperLib.NumericalAnalysis.integral_chord_pow_one`,
  `PaperLib.NumericalAnalysis.integral_chord_pow_two`,
  `PaperLib.NumericalAnalysis.integral_chord_pow_three`,
  `PaperLib.NumericalAnalysis.avfMap_affine`,
  `PaperLib.NumericalAnalysis.avfMap_cubic_eq_simpson`,
  `PaperLib.NumericalAnalysis.continuousLinearMap_avfMap_cubic_eq_simpsonAvg`,
  `PaperLib.NumericalAnalysis.avfMap_real_cubic_eq_simpsonAvg`.
- Concrete non-vacuity and sharpness witnesses:
  `PaperLib.NumericalAnalysis.quarticOscillator_isAVFStep_iff`,
  `PaperLib.NumericalAnalysis.quarticOscillator_hamiltonian_eq`,
  `PaperLib.NumericalAnalysis.exists_quarticOscillator_avfStep`,
  `PaperLib.NumericalAnalysis.quarticOscillator_implicitMidpoint_ne`,
  `PaperLib.NumericalAnalysis.exists_quarticOscillator_implicitMidpoint_ne`,
  `PaperLib.NumericalAnalysis.nonConstantSkewField_isAVFStep`,
  `PaperLib.NumericalAnalysis.nonConstantSkew_hamiltonian_drift`,
  `PaperLib.NumericalAnalysis.nonConstantSkew_hamiltonian_ne`.

## References

- G. R. W. Quispel and D. I. McLaren, *A new class of energy-preserving numerical integration
  methods*, J. Phys. A **41** (2008), no. 4, 045206, 7 pp.
- E. Celledoni, R. I. McLachlan, B. Owren, and G. R. W. Quispel, *Energy-preserving integrators
  and the structure of B-series*, Found. Comput. Math. **10** (2010), no. 6, 673–693.
- E. Hairer, C. Lubich, and G. Wanner, *Geometric Numerical Integration: Structure-Preserving
  Algorithms for Ordinary Differential Equations*, 2nd ed., Springer Series in Computational
  Mathematics **31**, Springer-Verlag, Berlin, 2006.

## Tags

averaged vector field, AVF, energy-preserving integrator, Hamiltonian ODE, Simpson quadrature
-/

public section

open scoped InnerProductSpace Matrix

namespace PaperLib.NumericalAnalysis

/-! ### Averaged Vector Field Definitions and Basic Properties -/

section CoreDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The averaged vector field `∫ ξ in (0 : ℝ)..1, f ((1 - ξ) • x + ξ • x')` along the chord
from `x` to `x'`. -/
@[expose] noncomputable def avfMap (f : E → E) (x x' : E) : E :=
  ∫ ξ in (0 : ℝ)..1, f ((1 - ξ) • x + ξ • x')

/-- Definitional unfolding of `avfMap`. -/
lemma avfMap_def (f : E → E) :
    avfMap f = fun x x' ↦ ∫ ξ in (0 : ℝ)..1, f ((1 - ξ) • x + ξ • x') := rfl

/-- Evaluation formula for `avfMap`. -/
lemma avfMap_apply (f : E → E) (x x' : E) :
    avfMap f x x' = ∫ ξ in (0 : ℝ)..1, f ((1 - ξ) • x + ξ • x') := rfl

/-- Along a degenerate chord `x' = x` in a complete space, `avfMap f x x = f x`. -/
@[simp, grind =]
lemma avfMap_self [CompleteSpace E] (f : E → E) (x : E) : avfMap f x x = f x := by
  rw [avfMap_apply]
  have hconst : (fun ξ : ℝ ↦ f ((1 - ξ) • x + ξ • x)) = fun _ ↦ f x := by
    ext ξ; rw [← add_smul, sub_add_cancel, one_smul]
  rw [hconst, intervalIntegral.integral_const, sub_zero, one_smul]

/-- Coordinatewise evaluation of `avfMap` on a finite product space `ι → F` when the chord
integrand is interval-integrable. -/
theorem avfMap_pi_apply {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : (ι → F) → (ι → F)} {x x' : ι → F}
    (hf : IntervalIntegrable (fun ξ : ℝ ↦ f ((1 - ξ) • x + ξ • x')) MeasureTheory.volume 0 1)
    (i : ι) :
    avfMap f x x' i = ∫ ξ in (0 : ℝ)..1, f ((1 - ξ) • x + ξ • x') i := by
  rw [avfMap_apply]
  let p : (ι → F) →L[ℝ] F := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ F) i
  exact (p.intervalIntegral_comp_comm hf).symm

/-- Predicate asserting that `(x, x')` is a step of size `h` of the Averaged Vector Field (AVF)
method for `f`: `x' = x + h • avfMap f x x'`. -/
@[expose] def IsAVFStep (f : E → E) (h : ℝ) (x x' : E) : Prop :=
  x' = x + h • avfMap f x x'

/-- Definitional unfolding of `IsAVFStep`. -/
lemma isAVFStep_def (f : E → E) (h : ℝ) (x x' : E) :
    IsAVFStep f h x x' = (x' = x + h • avfMap f x x') := rfl

/-- Characterization of `IsAVFStep` via `x' = x + h • avfMap f x x'`. -/
@[grind =]
lemma isAVFStep_iff {f : E → E} {h : ℝ} {x x' : E} :
    IsAVFStep f h x x' ↔ x' = x + h • avfMap f x x' := Iff.rfl

/-- At step size `h = 0`, `IsAVFStep f 0 x x'` holds if and only if `x' = x`. -/
@[simp]
theorem isAVFStep_zero {f : E → E} {x x' : E} :
    IsAVFStep f 0 x x' ↔ x' = x := by
  simp [isAVFStep_iff]

/-- For nonzero step size `h ≠ 0`, `IsAVFStep f h x x'` is equivalent to the divided-difference
form `h⁻¹ • (x' - x) = avfMap f x x'`. -/
theorem isAVFStep_iff_div {f : E → E} {h : ℝ} (hh : h ≠ 0) {x x' : E} :
    IsAVFStep f h x x' ↔ h⁻¹ • (x' - x) = avfMap f x x' := by
  rw [isAVFStep_iff]
  constructor
  · intro hx'
    conv_lhs => rw [hx']
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hh, one_smul]
  · intro hdiv
    rw [← hdiv, smul_smul, mul_inv_cancel₀ hh, one_smul, add_sub_cancel]

/-- **Time-symmetry of `avfMap`**: reversing the chord endpoints leaves `avfMap` invariant. -/
theorem avfMap_comm (f : E → E) (x x' : E) : avfMap f x' x = avfMap f x x' := by
  have hsub : (fun ξ : ℝ ↦ f ((1 - ξ) • x' + ξ • x)) =
      fun ξ : ℝ ↦ f ((1 - (1 - ξ)) • x + (1 - ξ) • x') := by
    ext ξ; rw [sub_sub_cancel, add_comm]
  rw [avfMap_apply, hsub,
    intervalIntegral.integral_comp_sub_left (fun t ↦ f ((1 - t) • x + t • x')) 1]
  simp [avfMap_apply]

/-- **Time-symmetry of `IsAVFStep`**: `IsAVFStep f h x x'` holds if and only if
`IsAVFStep f (-h) x' x`. -/
theorem isAVFStep_swap_iff {f : E → E} {h : ℝ} {x x' : E} :
    IsAVFStep f h x x' ↔ IsAVFStep f (-h) x' x := by
  rw [isAVFStep_iff, isAVFStep_iff, avfMap_comm, neg_smul]
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · calc x = x + h • avfMap f x' x + -(h • avfMap f x' x) := by abel
      _ = x' + -(h • avfMap f x' x) := by rw [← h1]
  · calc x' = (x' + -(h • avfMap f x' x)) + h • avfMap f x' x := by abel
      _ = x + h • avfMap f x' x := by rw [← h2]

/-- Non-vacuity and non-tautology witnesses for `IsAVFStep` on any nontrivial normed space. -/
theorem exists_isAVFStep_and_not [Nontrivial E] :
    (∃ (f : E → E) (h : ℝ) (x x' : E), IsAVFStep f h x x') ∧
      (∃ (f : E → E) (h : ℝ) (x x' : E), ¬ IsAVFStep f h x x') := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨⟨0, 1, 0, 0, ?_⟩, ⟨0, 1, 0, v, ?_⟩⟩
  · simp [isAVFStep_iff, avfMap_apply]
  · simp [isAVFStep_iff, avfMap_apply, hv]

end CoreDefs

section AffineEquivariance

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Affine equivariance of `avfMap`**: if `g (A z + b) = A (f z)` for all `z`, and the chord
integrand for `f` from `x` to `x'` is interval-integrable on `[0, 1]`, then
`avfMap g (A x + b) (A x' + b) = A (avfMap f x x')`. -/
theorem avfMap_comp_affine (A : E →L[ℝ] F) (b : F) {f : E → E} {g : F → F}
    (hfg : ∀ z : E, g (A z + b) = A (f z)) {x x' : E}
    (hf : IntervalIntegrable (fun ξ : ℝ ↦ f ((1 - ξ) • x + ξ • x')) MeasureTheory.volume 0 1) :
    avfMap g (A x + b) (A x' + b) = A (avfMap f x x') := by
  have hchord : ∀ ξ : ℝ,
      (1 - ξ) • (A x + b) + ξ • (A x' + b) = A ((1 - ξ) • x + ξ • x') + b := fun ξ ↦ by
    rw [smul_add, smul_add, map_add, map_smul, map_smul]
    have hb : (1 - ξ) • b + ξ • b = b := by
      rw [← add_smul, sub_add_cancel, one_smul]
    calc (1 - ξ) • A x + (1 - ξ) • b + (ξ • A x' + ξ • b)
        = ((1 - ξ) • A x + ξ • A x') + ((1 - ξ) • b + ξ • b) := by abel
      _ = (1 - ξ) • A x + ξ • A x' + b := by rw [hb]
  rw [avfMap_apply, avfMap_apply]
  simp_rw [hchord, hfg]
  exact A.intervalIntegral_comp_comm hf

/-- Continuous-field specialization of `avfMap_comp_affine`. -/
theorem avfMap_comp_affine_of_continuous (A : E →L[ℝ] F) (b : F) {f : E → E} {g : F → F}
    (hfg : ∀ z : E, g (A z + b) = A (f z)) (hf : Continuous f) (x x' : E) :
    avfMap g (A x + b) (A x' + b) = A (avfMap f x x') :=
  avfMap_comp_affine A b hfg ((hf.comp (by fun_prop)).intervalIntegrable 0 1)

/-- **Affine equivariance of `IsAVFStep`**: if `g (A z + b) = A (f z)` for all `z` and the chord
integrand for `f` from `x` to `x'` is interval-integrable, then `IsAVFStep f h x x'` transports to
`IsAVFStep g h (A x + b) (A x' + b)`. -/
theorem IsAVFStep.map_affine {f : E → E} {h : ℝ} {x x' : E} (hstep : IsAVFStep f h x x')
    (A : E →L[ℝ] F) (b : F) {g : F → F} (hfg : ∀ z : E, g (A z + b) = A (f z))
    (hf : IntervalIntegrable (fun ξ : ℝ ↦ f ((1 - ξ) • x + ξ • x')) MeasureTheory.volume 0 1) :
    IsAVFStep g h (A x + b) (A x' + b) := by
  rw [isAVFStep_iff, avfMap_comp_affine A b hfg hf]
  have hx' := isAVFStep_iff.mp hstep
  calc A x' + b = A (x + h • avfMap f x x') + b := congrArg (fun z ↦ A z + b) hx'
    _ = (A x + b) + h • A (avfMap f x x') := by rw [map_add, map_smul]; abel

/-- Continuous-field specialization of `IsAVFStep.map_affine`. -/
theorem IsAVFStep.map_affine_of_continuous {f : E → E} {h : ℝ} {x x' : E}
    (hstep : IsAVFStep f h x x') (A : E →L[ℝ] F) (b : F) {g : F → F}
    (hfg : ∀ z : E, g (A z + b) = A (f z)) (hf : Continuous f) :
    IsAVFStep g h (A x + b) (A x' + b) :=
  hstep.map_affine A b hfg ((hf.comp (by fun_prop)).intervalIntegrable 0 1)

end AffineEquivariance

/-! ### Exact Energy Preservation for Constant Skew-Symmetric Hamiltonian ODEs -/

section EnergyPreservation

/-- **Exact energy preservation for AVF in real Hilbert spaces**: if `A : E →L[ℝ] E` is
skew-adjoint, `H : E → ℝ` has gradient `g` along the chord from `x` to `x'` (`HasFDerivAt H
(innerSL ℝ (g ((1 - t) • x + t • x'))) ((1 - t) • x + t • x')` for `t ∈ [0, 1]`), the chord
integrand `t ↦ g ((1 - t) • x + t • x')` is interval-integrable on `[0, 1]`, and `f y = A (g y)`
for all `y`, then every AVF step preserves `H`: `H x' = H x`. -/
theorem IsAVFStep.inner_hamiltonian_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E}
    (hA : ∀ u v : E, ⟪A u, v⟫_ℝ = -⟪u, A v⟫_ℝ) {H : E → ℝ} {f g : E → E} {h : ℝ} {x x' : E}
    (hstep : IsAVFStep f h x x') (hf : ∀ y : E, f y = A (g y))
    (hg : IntervalIntegrable (fun t : ℝ ↦ g ((1 - t) • x + t • x')) MeasureTheory.volume 0 1)
    (hH : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivAt H (innerSL ℝ (g ((1 - t) • x + t • x'))) ((1 - t) • x + t • x')) :
    H x' = H x := by
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • x'
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x' - x) t := fun t ↦ by
    have hrew : γ = fun s : ℝ ↦ x + s • (x' - x) := by
      ext s; dsimp [γ]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hrew]
    simpa using ((hasDerivAt_id t).smul_const (x' - x)).const_add x
  have hcomp_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ H (γ s)) (⟪g (γ t), x' - x⟫_ℝ) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact ((hH t ht).comp_hasDerivAt t (hγ_deriv t)).congr_deriv (by simp [innerSL_apply_apply, γ])
  have hcomp_int :
      IntervalIntegrable (fun t : ℝ ↦ ⟪g (γ t), x' - x⟫_ℝ) MeasureTheory.volume 0 1 := by
    have hi : IntervalIntegrable (fun t : ℝ ↦ (innerSL ℝ (x' - x)) (g (γ t)))
        MeasureTheory.volume 0 1 :=
      ⟨(innerSL ℝ (x' - x)).integrable_comp hg.1, (innerSL ℝ (x' - x)).integrable_comp hg.2⟩
    refine hi.congr (fun t _ ↦ ?_)
    dsimp [γ]
    exact (real_inner_comm (x' - x) (g ((1 - t) • x + t • x'))).symm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv hcomp_int
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = x' := by simp [γ]
  rw [hγ1, hγ0] at hftc
  let G : E := ∫ t in (0 : ℝ)..1, g (γ t)
  have havf : avfMap f x x' = A G := by
    rw [avfMap_apply]
    simp_rw [hf]
    exact A.intervalIntegral_comp_comm hg
  have hdiff : x' - x = h • A G := by
    conv_lhs => rw [isAVFStep_iff.mp hstep]
    rw [add_sub_cancel_left, havf]
  have hint_zero : (∫ t in (0 : ℝ)..1, ⟪g (γ t), x' - x⟫_ℝ) = 0 := by
    have hrew : (fun t : ℝ ↦ ⟪g (γ t), x' - x⟫_ℝ) =
        fun t ↦ h * (innerSL ℝ (A G)) (g (γ t)) := by
      ext t
      rw [hdiff, inner_smul_right, innerSL_apply_apply, real_inner_comm]
    rw [hrew, intervalIntegral.integral_const_mul,
      (innerSL ℝ (A G)).intervalIntegral_comp_comm hg, innerSL_apply_apply]
    have hskew : ⟪A G, G⟫_ℝ = 0 := by
      have h1 := hA G G
      have h2 : ⟪G, A G⟫_ℝ = ⟪A G, G⟫_ℝ := real_inner_comm (A G) G
      linarith
    rw [hskew, mul_zero]
  linarith

/-- Continuous-field specialization of `IsAVFStep.inner_hamiltonian_eq`. -/
theorem IsAVFStep.inner_hamiltonian_eq_of_continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E}
    (hA : ∀ u v : E, ⟪A u, v⟫_ℝ = -⟪u, A v⟫_ℝ) {H : E → ℝ} {f g : E → E} {h : ℝ} {x x' : E}
    (hstep : IsAVFStep f h x x') (hf : ∀ y : E, f y = A (g y)) (hg : Continuous g)
    (hH : ∀ y : E, HasFDerivAt H (innerSL ℝ (g y)) y) : H x' = H x :=
  hstep.inner_hamiltonian_eq hA hf ((hg.comp (by fun_prop)).intervalIntegrable 0 1)
    (fun t _ ↦ hH ((1 - t) • x + t • x'))

/-- **Exact energy preservation for AVF on `ι → ℝ` with a constant skew-symmetric matrix**:
if `Sᵀ = -S`, `g : (ι → ℝ) → (ι → ℝ)` is continuous, `H` satisfies
`HasFDerivAt H (∑ i, g y i • ContinuousLinearMap.proj i) y` everywhere, and `f y = S *ᵥ g y`,
then every AVF step preserves `H`: `H x' = H x`. -/
theorem IsAVFStep.matrix_hamiltonian_eq {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : Sᵀ = -S) {H : (ι → ℝ) → ℝ} {f g : (ι → ℝ) → (ι → ℝ)} {h : ℝ} {x x' : ι → ℝ}
    (hstep : IsAVFStep f h x x') (hf : ∀ y : ι → ℝ, f y = S *ᵥ g y) (hg : Continuous g)
    (hH : ∀ y : ι → ℝ,
      HasFDerivAt H (∑ i : ι, g y i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
        y) :
    H x' = H x := by
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := EuclideanSpace.equiv ι ℝ
  let Slin : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun v ↦ S *ᵥ v
      map_add' := Matrix.mulVec_add S
      map_smul' := fun c v ↦ by simp [Matrix.mulVec_smul] }
  let A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    e.symm.toContinuousLinearMap.comp (Slin.toContinuousLinearMap.comp e.toContinuousLinearMap)
  let Hₑ : EuclideanSpace ℝ ι → ℝ := fun u ↦ H (e u)
  let gₑ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun u ↦ e.symm (g (e u))
  let fₑ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun u ↦ e.symm (f (e u))
  have hA : ∀ u v : EuclideanSpace ℝ ι, ⟪A u, v⟫_ℝ = -⟪u, A v⟫_ℝ := fun u v ↦ by
    have hinner : ∀ a b : EuclideanSpace ℝ ι, ⟪a, b⟫_ℝ = (e b) ⬝ᵥ (e a) := fun a b ↦ by
      simp [PiLp.inner_apply, dotProduct, mul_comm, e]
    have heA : ∀ w : EuclideanSpace ℝ ι, e (A w) = S *ᵥ (e w) := fun w ↦ by
      simp [A, Slin]
    rw [hinner (A u) v, hinner u (A v), heA u, heA v, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hS, Matrix.neg_mulVec, neg_dotProduct]
  have hstepₑ : IsAVFStep fₑ h (e.symm x) (e.symm x') := by
    have h0 := hstep.map_affine_of_continuous e.symm.toContinuousLinearMap 0
      (g := fₑ) (fun z ↦ by simp [fₑ])
    have hf_cont : Continuous f := by
      have hf_eq : f = (fun v ↦ S *ᵥ v) ∘ g := funext hf
      rw [hf_eq]
      exact Slin.toContinuousLinearMap.continuous.comp hg
    simpa only [add_zero, ContinuousLinearEquiv.coe_coe] using h0 hf_cont
  have hfₑ : ∀ u : EuclideanSpace ℝ ι, fₑ u = A (gₑ u) := fun u ↦ by
    simp [fₑ, A, gₑ, Slin, hf (e u)]
  have hgₑ : Continuous gₑ := e.symm.continuous.comp (hg.comp e.continuous)
  have hHₑ : ∀ u : EuclideanSpace ℝ ι, HasFDerivAt Hₑ (innerSL ℝ (gₑ u)) u := fun u ↦ by
    have hcomp := (hH (e u)).comp u e.toContinuousLinearMap.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
      innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gₑ, e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  have hpres := hstepₑ.inner_hamiltonian_eq_of_continuous hA hfₑ hgₑ hHₑ
  dsimp [Hₑ] at hpres
  simpa [e.apply_symm_apply] using hpres

end EnergyPreservation

/-! ### Monomial Chord Integrals and Exact Quadrature / Simpson Evaluation -/

section ChordIntegralsAndSimpson

/-- **Beta-function chord monomial integral**: for all `p, q : ℕ`,
`∫ ξ in (0 : ℝ)..1, (1 - ξ) ^ p * ξ ^ q = (p ! * q !) / (p + q + 1)!`. -/
theorem integral_one_sub_pow_mul_pow (p q : ℕ) :
    ∫ ξ in (0 : ℝ)..1, (1 - ξ) ^ p * ξ ^ q =
      ((p.factorial * q.factorial : ℕ) : ℝ) / (((p + q + 1).factorial : ℕ) : ℝ) := by
  induction p generalizing q with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, zero_add, integral_pow, one_pow]
    have hq0 : q + 1 ≠ 0 := Nat.succ_ne_zero q
    rw [zero_pow hq0, sub_zero, Nat.factorial_succ]
    have hqf : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.factorial_ne_zero
    have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
  | succ p ih =>
    let F : ℝ → ℝ := fun ξ ↦ (1 - ξ) ^ (p + 1) * ξ ^ (q + 1)
    let I₁ : ℝ → ℝ := fun ξ ↦ (1 - ξ) ^ p * ξ ^ (q + 1)
    let I₂ : ℝ → ℝ := fun ξ ↦ (1 - ξ) ^ (p + 1) * ξ ^ q
    have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (((q : ℝ) + 1) * I₂ ξ - ((p : ℝ) + 1) * I₁ ξ) ξ := fun ξ _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (p + 1))
          (-(((p : ℝ) + 1) * (1 - ξ) ^ p)) ξ := by
        have hcomp := ((hasDerivAt_id' ξ).const_sub 1).fun_pow (p + 1)
        refine hcomp.congr_deriv ?_
        simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
        ring
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ (q + 1)) (((q : ℝ) + 1) * ξ ^ q) ξ := by
        simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (q + 1) ξ
      exact (h1.mul h2).congr_deriv (by dsimp [I₁, I₂]; ring)
    have hi1 : IntervalIntegrable I₁ MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous I₁).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable I₂ MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous I₂).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hi2.const_mul ((q : ℝ) + 1)).sub (hi1.const_mul ((p : ℝ) + 1)))
    have hF0 : F 0 = 0 := by simp [F, zero_pow (Nat.succ_ne_zero q)]
    have hF1 : F 1 = 0 := by simp [F, zero_pow (Nat.succ_ne_zero p)]
    rw [hF1, hF0, sub_self, intervalIntegral.integral_sub
        (hi2.const_mul ((q : ℝ) + 1)) (hi1.const_mul ((p : ℝ) + 1)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    have heq : ((q : ℝ) + 1) * ∫ ξ in (0 : ℝ)..1, I₂ ξ =
        ((p : ℝ) + 1) * ∫ ξ in (0 : ℝ)..1, I₁ ξ := by linarith
    have hrec := ih (q + 1)
    have hI2 : ∫ ξ in (0 : ℝ)..1, I₂ ξ =
        (((p : ℝ) + 1) / ((q : ℝ) + 1)) * ∫ ξ in (0 : ℝ)..1, I₁ ξ := by
      have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hq1]
      linarith [heq]
    rw [show (fun ξ : ℝ ↦ (1 - ξ) ^ (p + 1) * ξ ^ q) = I₂ from rfl, hI2]
    dsimp [I₁]
    rw [hrec]
    have hfac1 : (p + 1).factorial = (p + 1) * p.factorial := Nat.factorial_succ p
    have hfac2 : (q + 1).factorial = (q + 1) * q.factorial := Nat.factorial_succ q
    have hden : ((p + (q + 1) + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
    rw [show p + 1 + q + 1 = p + (q + 1) + 1 by omega, hfac1, hfac2]
    push_cast
    field_simp

/-- **Chord power integral**: for all `a, b : ℝ` and `k : ℕ`,
`(b - a) * ∫ ξ in (0 : ℝ)..1, ((1 - ξ) * a + ξ * b) ^ k = (b ^ (k + 1) - a ^ (k + 1)) / (k + 1)`. -/
theorem integral_chord_pow (a b : ℝ) (k : ℕ) :
    (b - a) * ∫ ξ in (0 : ℝ)..1, ((1 - ξ) * a + ξ * b) ^ k =
      (b ^ (k + 1) - a ^ (k + 1)) / ((k : ℝ) + 1) := by
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have hrew : (fun ξ : ℝ ↦ ((1 - ξ) * a + ξ * b) ^ k) =
        fun ξ ↦ ((b - a) * ξ + a) ^ k := by
      ext ξ; ring
    have hcomp := intervalIntegral.integral_comp_mul_add (f := fun u : ℝ ↦ u ^ k)
      (a := (0 : ℝ)) (b := 1) hba a
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul, integral_pow] at hcomp
    rw [hrew, hcomp, ← mul_assoc, mul_inv_cancel₀ hba, one_mul]

/-- Closed form of the linear chord integral without endpoint division. -/
theorem integral_chord_pow_one (a b : ℝ) :
    ∫ ξ in (0 : ℝ)..1, ((1 - ξ) * a + ξ * b) = (a + b) / 2 := by
  by_cases hab : a = b
  · subst hab
    have hc : (fun ξ : ℝ ↦ (1 - ξ) * a + ξ * a) = fun _ ↦ a := by ext ξ; ring
    rw [hc, intervalIntegral.integral_const]; simp
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have h1 := integral_chord_pow a b 1
    simp only [pow_one, Nat.cast_one] at h1
    apply mul_left_cancel₀ hba
    linarith

/-- Closed form of the quadratic chord integral without endpoint division. -/
theorem integral_chord_pow_two (a b : ℝ) :
    ∫ ξ in (0 : ℝ)..1, ((1 - ξ) * a + ξ * b) ^ 2 = (a ^ 2 + a * b + b ^ 2) / 3 := by
  by_cases hab : a = b
  · subst hab
    have hc : (fun ξ : ℝ ↦ ((1 - ξ) * a + ξ * a) ^ 2) = fun _ ↦ a ^ 2 := by ext ξ; ring
    rw [hc, intervalIntegral.integral_const]; simp only [sub_zero, one_smul]; ring
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have h2 := integral_chord_pow a b 2
    simp only [Nat.cast_ofNat] at h2
    apply mul_left_cancel₀ hba
    linarith

/-- Closed form of the cubic chord integral without endpoint division. -/
theorem integral_chord_pow_three (a b : ℝ) :
    ∫ ξ in (0 : ℝ)..1, ((1 - ξ) * a + ξ * b) ^ 3 =
      (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) / 4 := by
  by_cases hab : a = b
  · subst hab
    have hc : (fun ξ : ℝ ↦ ((1 - ξ) * a + ξ * a) ^ 3) = fun _ ↦ a ^ 3 := by ext ξ; ring
    rw [hc, intervalIntegral.integral_const]; simp only [sub_zero, one_smul]; ring
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have h3 := integral_chord_pow a b 3
    simp only [Nat.cast_ofNat] at h3
    apply mul_left_cancel₀ hba
    linarith

section AffineAndSimpsonExactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Exactness of AVF on affine vector fields**: for `L : E →L[ℝ] E` and `c : E`,
`avfMap (fun z ↦ L z + c) x x' = L ((1 / 2 : ℝ) • (x + x')) + c`. -/
theorem avfMap_affine (L : E →L[ℝ] E) (c x x' : E) :
    avfMap (fun z ↦ L z + c) x x' = L ((1 / 2 : ℝ) • (x + x')) + c := by
  have hiL : IntervalIntegrable (fun ξ : ℝ ↦ L ((1 - ξ) • x + ξ • x'))
      MeasureTheory.volume 0 1 :=
    (L.continuous.comp (by fun_prop)).intervalIntegrable 0 1
  have hic : IntervalIntegrable (fun _ : ℝ ↦ c) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hint_chord : ∫ ξ in (0 : ℝ)..1, ((1 - ξ) • x + ξ • x') = (1 / 2 : ℝ) • (x + x') := by
    have h1 : IntervalIntegrable (fun ξ : ℝ ↦ (1 - ξ) • x) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous fun ξ : ℝ ↦ (1 - ξ) • x).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun ξ : ℝ ↦ ξ • x') MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous fun ξ : ℝ ↦ ξ • x').intervalIntegrable 0 1
    have hi_one_sub : ∫ ξ in (0 : ℝ)..1, (1 - ξ) = 1 / 2 := by
      simpa using integral_one_sub_pow_mul_pow 1 0
    have hi_id : ∫ ξ in (0 : ℝ)..1, ξ = 1 / 2 := by
      simp [integral_id]
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_smul_const, hi_one_sub, hi_id, smul_add]
  rw [avfMap_apply, intervalIntegral.integral_add hiL hic,
    L.intervalIntegral_comp_comm ((by fun_prop : Continuous fun ξ : ℝ ↦
      (1 - ξ) • x + ξ • x').intervalIntegrable 0 1),
    intervalIntegral.integral_const, sub_zero, one_smul, hint_chord]

/-- **Simpson exactness along vector-valued cubic chords**: if along the chord from `x` to `x'`,
`f ((1 - ξ) • x + ξ • x') = c₀ + ξ • c₁ + ξ ^ 2 • c₂ + ξ ^ 3 • c₃` for all `ξ ∈ [0, 1]`, then
`avfMap f x x' = (1 / 6 : ℝ) • (f x + 4 • f ((1 / 2 : ℝ) • (x + x')) + f x')`. -/
theorem avfMap_cubic_eq_simpson {f : E → E} {x x' c₀ c₁ c₂ c₃ : E}
    (hf : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      f ((1 - ξ) • x + ξ • x') = c₀ + ξ • c₁ + ξ ^ 2 • c₂ + ξ ^ 3 • c₃) :
    avfMap f x x' = (1 / 6 : ℝ) • (f x + (4 : ℝ) • f ((1 / 2 : ℝ) • (x + x')) + f x') := by
  have hcongr : avfMap f x x' =
      ∫ ξ in (0 : ℝ)..1, (c₀ + ξ • c₁ + ξ ^ 2 • c₂ + ξ ^ 3 • c₃) := by
    rw [avfMap_apply]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hξ
    exact hf ξ hξ
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ c₀) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hi1 : IntervalIntegrable (fun ξ : ℝ ↦ ξ • c₁) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun ξ : ℝ ↦ ξ • c₁).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun ξ : ℝ ↦ ξ ^ 2 • c₂) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun ξ : ℝ ↦ ξ ^ 2 • c₂).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun ξ : ℝ ↦ ξ ^ 3 • c₃) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun ξ : ℝ ↦ ξ ^ 3 • c₃).intervalIntegrable 0 1
  have hint : avfMap f x x' =
      c₀ + (1 / 2 : ℝ) • c₁ + (1 / 3 : ℝ) • c₂ + (1 / 4 : ℝ) • c₃ := by
    rw [hcongr, intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
      intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1,
      intervalIntegral.integral_const, sub_zero, one_smul,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_smul_const, integral_id, integral_pow, integral_pow]
    norm_num
  have hfx : f x = c₀ := by
    have h0 := hf 0 ⟨le_rfl, zero_le_one⟩
    simpa using h0
  have hfmid : f ((1 / 2 : ℝ) • (x + x')) =
      c₀ + (1 / 2 : ℝ) • c₁ + (1 / 4 : ℝ) • c₂ + (1 / 8 : ℝ) • c₃ := by
    have hm := hf (1 / 2) ⟨by norm_num, by norm_num⟩
    have hpt : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • x' = (1 / 2 : ℝ) • (x + x') := by
      rw [smul_add]; norm_num
    rw [hpt] at hm
    simpa [one_div] using hm.trans (by module)
  have hfx' : f x' = c₀ + c₁ + c₂ + c₃ := by
    have h1 := hf 1 ⟨zero_le_one, le_rfl⟩
    simpa using h1
  rw [hint, hfx, hfmid, hfx']
  module

/-- **Coordinate Simpson quadrature exactness via `Quadrature.mul_simpsonAvg_cubic_poly`**:
if a scalar continuous linear functional `ℓ : E →L[ℝ] ℝ` reduces `f` along the chord to a cubic
polynomial on `[0, 1]` and `ξ ↦ f ((1 - ξ) • x + ξ • x')` is interval-integrable, then
`ℓ (avfMap f x x')` coincides with `Quadrature.simpsonAvg` on `[0, 1]`. -/
theorem continuousLinearMap_avfMap_cubic_eq_simpsonAvg (ℓ : E →L[ℝ] ℝ) {f : E → E}
    {x x' : E} {c₀ c₁ c₂ c₃ : ℝ}
    (hf_int : IntervalIntegrable (fun ξ : ℝ ↦ f ((1 - ξ) • x + ξ • x')) MeasureTheory.volume 0 1)
    (hpoly : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      ℓ (f ((1 - ξ) • x + ξ • x')) = c₀ + c₁ * ξ + c₂ * ξ ^ 2 + c₃ * ξ ^ 3) :
    ℓ (avfMap f x x') = Quadrature.simpsonAvg (fun ξ : ℝ ↦ ℓ (f ((1 - ξ) • x + ξ • x'))) 0 1 := by
  have hL : ℓ (avfMap f x x') = ∫ ξ in (0 : ℝ)..1, (c₀ + c₁ * ξ + c₂ * ξ ^ 2 + c₃ * ξ ^ 3) := by
    rw [avfMap_apply, ← ℓ.intervalIntegral_comp_comm hf_int]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hξ
    exact hpoly ξ hξ
  have hsimp := Quadrature.mul_simpsonAvg_cubic_poly 0 1 c₀ c₁ c₂ c₃
  rw [sub_zero, one_mul] at hsimp
  rw [hL, ← hsimp, Quadrature.simpsonAvg_def, Quadrature.simpsonAvg_def]
  have h0 := hpoly 0 ⟨le_rfl, zero_le_one⟩
  have hm := hpoly ((0 + 1) / 2) ⟨by norm_num, by norm_num⟩
  have h1 := hpoly 1 ⟨zero_le_one, le_rfl⟩
  norm_num at h0 hm h1 ⊢
  linarith

/-- Scalar specialization of `continuousLinearMap_avfMap_cubic_eq_simpsonAvg` on `ℝ`. -/
theorem avfMap_real_cubic_eq_simpsonAvg {f : ℝ → ℝ} {x x' c₀ c₁ c₂ c₃ : ℝ}
    (hf : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      f ((1 - ξ) * x + ξ * x') = c₀ + c₁ * ξ + c₂ * ξ ^ 2 + c₃ * ξ ^ 3) :
    avfMap f x x' = Quadrature.simpsonAvg (fun ξ : ℝ ↦ f ((1 - ξ) * x + ξ * x')) 0 1 := by
  have hf_int :
      IntervalIntegrable (fun ξ : ℝ ↦ f ((1 - ξ) • x + ξ • x')) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    have hpoly_cont : Continuous (fun ξ : ℝ ↦ c₀ + c₁ * ξ + c₂ * ξ ^ 2 + c₃ * ξ ^ 3) := by
      fun_prop
    exact hpoly_cont.continuousOn.congr fun ξ hξ ↦ by simpa [smul_eq_mul] using hf ξ hξ
  simpa [smul_eq_mul] using
    continuousLinearMap_avfMap_cubic_eq_simpsonAvg (ContinuousLinearMap.id ℝ ℝ) hf_int
      (fun ξ hξ ↦ by simpa [smul_eq_mul] using hf ξ hξ)

end AffineAndSimpsonExactness

end ChordIntegralsAndSimpson

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Planar quartic oscillator Hamiltonian $H(x) = x_0^2 / 2 + x_1^4 / 4$. -/
@[expose] noncomputable def quarticOscillatorHamiltonian (x : Fin 2 → ℝ) : ℝ :=
  x 0 ^ 2 / 2 + x 1 ^ 4 / 4

/-- Definitional unfolding of `quarticOscillatorHamiltonian`. -/
lemma quarticOscillatorHamiltonian_def :
    quarticOscillatorHamiltonian = fun x : Fin 2 → ℝ ↦ x 0 ^ 2 / 2 + x 1 ^ 4 / 4 := rfl

/-- Evaluation formula for `quarticOscillatorHamiltonian`. -/
@[simp, grind =]
lemma quarticOscillatorHamiltonian_apply (x : Fin 2 → ℝ) :
    quarticOscillatorHamiltonian x = x 0 ^ 2 / 2 + x 1 ^ 4 / 4 := rfl

/-- Planar quartic oscillator Hamiltonian vector field $f(x) = (-x_1^3, x_0)$. -/
@[expose] def quarticOscillatorField (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-(x 1 ^ 3), x 0]

/-- Definitional unfolding of `quarticOscillatorField`. -/
lemma quarticOscillatorField_def :
    quarticOscillatorField = fun x : Fin 2 → ℝ ↦ ![-(x 1 ^ 3), x 0] := rfl

/-- First component of `quarticOscillatorField`. -/
@[simp, grind =]
lemma quarticOscillatorField_zero (x : Fin 2 → ℝ) :
    quarticOscillatorField x 0 = -(x 1 ^ 3) := rfl

/-- Second component of `quarticOscillatorField`. -/
@[simp, grind =]
lemma quarticOscillatorField_one (x : Fin 2 → ℝ) :
    quarticOscillatorField x 1 = x 0 := rfl

private lemma continuous_quarticOscillatorField : Continuous quarticOscillatorField := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact ((continuous_apply (1 : Fin 2) (A := fun _ ↦ ℝ)).pow 3).neg
  · exact continuous_apply (0 : Fin 2) (A := fun _ ↦ ℝ)

/-- **Explicit AVF step relation for the planar quartic oscillator**: `IsAVFStep` holds if and
only if `x' 0 = x 0 - h * ((x 1 ^ 3 + x 1 ^ 2 * x' 1 + x 1 * x' 1 ^ 2 + x' 1 ^ 3) / 4)` and
`x' 1 = x 1 + h * ((x 0 + x' 0) / 2)`. -/
theorem quarticOscillator_isAVFStep_iff (h : ℝ) (x x' : Fin 2 → ℝ) :
    IsAVFStep quarticOscillatorField h x x' ↔
      x' 0 = x 0 - h * ((x 1 ^ 3 + x 1 ^ 2 * x' 1 + x 1 * x' 1 ^ 2 + x' 1 ^ 3) / 4) ∧
        x' 1 = x 1 + h * ((x 0 + x' 0) / 2) := by
  have hint : IntervalIntegrable
      (fun ξ : ℝ ↦ quarticOscillatorField ((1 - ξ) • x + ξ • x')) MeasureTheory.volume 0 1 :=
    (continuous_quarticOscillatorField.comp (by fun_prop)).intervalIntegrable 0 1
  have havf0 : avfMap quarticOscillatorField x x' 0 =
      -((x 1 ^ 3 + x 1 ^ 2 * x' 1 + x 1 * x' 1 ^ 2 + x' 1 ^ 3) / 4) := by
    rw [avfMap_pi_apply hint 0]
    simp only [quarticOscillatorField_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      intervalIntegral.integral_neg, integral_chord_pow_three]
  have havf1 : avfMap quarticOscillatorField x x' 1 = (x 0 + x' 0) / 2 := by
    rw [avfMap_pi_apply hint 1]
    simp only [quarticOscillatorField_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      integral_chord_pow_one]
  rw [isAVFStep_iff, funext_iff, Fin.forall_fin_two]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, havf0, havf1, mul_neg, ← sub_eq_add_neg]

private lemma hasFDerivAt_coord_pow_div (i : Fin 2) (k : ℕ) (hk : (k : ℝ) ≠ 0)
    (y : Fin 2 → ℝ) :
    HasFDerivAt (fun z : Fin 2 → ℝ ↦ z i ^ k / (k : ℝ))
      ((y i ^ (k - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) y := by
  have hpi : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt
  refine (((hpi.pow k).const_mul ((k : ℝ)⁻¹)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ by rw [div_eq_inv_mul])).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul]
  field_simp

/-- **Positive witness (quartic oscillator)**: every AVF step of `quarticOscillatorField`
preserves `quarticOscillatorHamiltonian` identically. -/
theorem quarticOscillator_hamiltonian_eq {h : ℝ} {x x' : Fin 2 → ℝ}
    (hstep : IsAVFStep quarticOscillatorField h x x') :
    quarticOscillatorHamiltonian x' = quarticOscillatorHamiltonian x := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i.1, j.1 with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0
  let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦ ![y 0, y 1 ^ 3]
  have hS : Sᵀ = -S := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hf : ∀ y : Fin 2 → ℝ, quarticOscillatorField y = S *ᵥ g y := fun y ↦ by
    ext i; fin_cases i <;> simp [S, g, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hg : Continuous g := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_apply (0 : Fin 2) (A := fun _ ↦ ℝ)
    · exact (continuous_apply (1 : Fin 2) (A := fun _ ↦ ℝ)).pow 3
  have hH : ∀ y : Fin 2 → ℝ,
      HasFDerivAt quarticOscillatorHamiltonian
        (∑ i : Fin 2, g y i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i)
        y := fun y ↦ by
    have hd0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0 ^ 2 / 2)
        (y 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) y := by
      simpa using hasFDerivAt_coord_pow_div 0 2 (by norm_num) y
    have hd1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 1 ^ 4 / 4)
        ((y 1 ^ 3) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) y := by
      simpa using hasFDerivAt_coord_pow_div 1 4 (by norm_num) y
    have hadd := hd0.add hd1
    have hsum : (∑ i : Fin 2,
        g y i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) =
        y 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          (y 1 ^ 3) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 := by
      simp [Fin.sum_univ_two, g]
    rw [hsum]
    exact hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ rfl)
  exact hstep.matrix_hamiltonian_eq hS hf hg hH

/-- Existence of a concrete AVF step from `![0, 1]` at `h = 1` for the quartic oscillator,
preserving the Hamiltonian `H = 1 / 4`. -/
theorem exists_quarticOscillator_avfStep :
    ∃ x' : Fin 2 → ℝ, IsAVFStep quarticOscillatorField 1 ![0, 1] x' ∧
      quarticOscillatorHamiltonian x' = quarticOscillatorHamiltonian ![0, 1] := by
  let p : ℝ → ℝ := fun w ↦ w ^ 3 + w ^ 2 + 9 * w - 7
  have hp_cont : ContinuousOn p (Set.Icc 0 1) := (by fun_prop : Continuous p).continuousOn
  have hp0 : p 0 ≤ 0 := by norm_num [p]
  have hp1 : 0 ≤ p 1 := by norm_num [p]
  obtain ⟨w, _, hw⟩ := intermediate_value_Icc (zero_le_one' ℝ) hp_cont ⟨hp0, hp1⟩
  let x' : Fin 2 → ℝ := ![-(1 + w + w ^ 2 + w ^ 3) / 4, w]
  have hstep : IsAVFStep quarticOscillatorField 1 ![0, 1] x' := by
    rw [quarticOscillator_isAVFStep_iff]
    dsimp [p] at hw
    constructor <;> simp only [x', Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      linarith
  exact ⟨x', hstep, quarticOscillator_hamiltonian_eq hstep⟩

/-- Every stage solution of the implicit midpoint method for the planar quartic oscillator at
`h = 1` and `x = ![0, 1]` fails to preserve `quarticOscillatorHamiltonian`. -/
theorem quarticOscillator_implicitMidpoint_ne {Y : Fin 1 → (Fin 2 → ℝ)}
    (hY : implicitMidpointTableau.IsStageSolution quarticOscillatorField 1 ![0, 1] Y) :
    quarticOscillatorHamiltonian
        (implicitMidpointTableau.stageOut quarticOscillatorField 1 ![0, 1] Y) ≠
      quarticOscillatorHamiltonian ![0, 1] := by
  rw [ButcherTableau.isStageSolution_iff_forall] at hY
  have hY0 := hY 0
  rw [Fin.sum_univ_one] at hY0
  have hu : Y 0 0 = -(Y 0 1 ^ 3) / 2 := by
    have h0 := congrFun hY0 0
    simp only [implicitMidpointTableau_matrix_apply, one_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, quarticOscillatorField_zero] at h0
    linarith
  have hv_eq : Y 0 1 = 1 + Y 0 0 / 2 := by
    have h1 := congrFun hY0 1
    simp only [implicitMidpointTableau_matrix_apply, one_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, quarticOscillatorField_one] at h1
    linarith
  set v : ℝ := Y 0 1
  have hcubic : v ^ 3 + 4 * v - 4 = 0 := by linarith
  have hout0 :
      implicitMidpointTableau.stageOut quarticOscillatorField 1 ![0, 1] Y 0 = 4 * v - 4 := by
    rw [ButcherTableau.stageOut_apply, Fin.sum_univ_one]
    simp only [implicitMidpointTableau_weights_apply, one_smul, Pi.add_apply,
      Matrix.cons_val_zero, quarticOscillatorField_zero]
    linarith
  have hout1 :
      implicitMidpointTableau.stageOut quarticOscillatorField 1 ![0, 1] Y 1 = 2 * v - 1 := by
    rw [ButcherTableau.stageOut_apply, Fin.sum_univ_one]
    simp only [implicitMidpointTableau_weights_apply, one_smul, Pi.add_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, quarticOscillatorField_one]
    linarith
  intro hpres
  rw [quarticOscillatorHamiltonian_apply, quarticOscillatorHamiltonian_apply, hout0, hout1] at hpres
  have hinit : (![(0 : ℝ), 1] 0) ^ 2 / 2 + (![(0 : ℝ), 1] 1) ^ 4 / 4 = 1 / 4 := by norm_num
  rw [hinit] at hpres
  have hquad : v ^ 2 - 15 * v + 12 = 0 := by
    have hid : (4 * v - 4) ^ 2 / 2 + (2 * v - 1) ^ 4 / 4 - 1 / 4 =
        (4 * v - 8) * (v ^ 3 + 4 * v - 4) - 2 * (v ^ 2 - 15 * v + 12) := by ring
    rw [hcubic, mul_zero, zero_sub] at hid
    linarith
  have hlin : 217 * v - 184 = 0 := by
    have hid2 : (v + 15) * (v ^ 2 - 15 * v + 12) - (v ^ 3 + 4 * v - 4) =
        -(217 * v - 184) := by ring
    rw [hquad, hcubic, mul_zero, sub_zero] at hid2
    linarith
  have hv_val : v = 184 / 217 := by linarith
  rw [hv_val] at hquad
  norm_num at hquad

/-- **Sharpness witness 1**: the implicit midpoint method (`collocation ![(1 / 2 : ℝ)] =
implicitMidpointTableau`) admits a stage solution for the quartic oscillator at `h = 1`,
`x = ![0, 1]` whose step output strictly fails to preserve `quarticOscillatorHamiltonian`. -/
theorem exists_quarticOscillator_implicitMidpoint_ne :
    ∃ Y : Fin 1 → (Fin 2 → ℝ),
      (ButcherTableau.collocation ![(1 / 2 : ℝ)]).IsStageSolution
          quarticOscillatorField 1 ![0, 1] Y ∧
        quarticOscillatorHamiltonian
            ((ButcherTableau.collocation ![(1 / 2 : ℝ)]).stageOut
              quarticOscillatorField 1 ![0, 1] Y) ≠
          quarticOscillatorHamiltonian ![0, 1] := by
  let p : ℝ → ℝ := fun v ↦ v ^ 3 + 4 * v - 4
  have hp_cont : ContinuousOn p (Set.Icc 0 1) := (by fun_prop : Continuous p).continuousOn
  obtain ⟨v, _, hv⟩ := intermediate_value_Icc (zero_le_one' ℝ) hp_cont
    (⟨by norm_num [p], by norm_num [p]⟩ : (0 : ℝ) ∈ Set.Icc (p 0) (p 1))
  let Y : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![-(v ^ 3) / 2, v]
  have hY : implicitMidpointTableau.IsStageSolution quarticOscillatorField 1 ![0, 1] Y := by
    rw [ButcherTableau.isStageSolution_iff_forall]
    intro i
    rw [Fin.eq_zero i, Fin.sum_univ_one, funext_iff, Fin.forall_fin_two]
    dsimp [p] at hv
    constructor
    · simp only [implicitMidpointTableau_matrix_apply, one_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, quarticOscillatorField_zero, Y]
      ring
    · simp only [implicitMidpointTableau_matrix_apply, one_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, quarticOscillatorField_one, Y]
      linarith
  rw [ButcherTableau.collocation_midpoint]
  exact ⟨Y, hY, quarticOscillator_implicitMidpoint_ne hY⟩

/-- Planar Hamiltonian $H(x) = x_0^2 / 2 + x_1$ for the non-constant skew-matrix counterexample. -/
@[expose] noncomputable def nonConstantSkewHamiltonian (x : Fin 2 → ℝ) : ℝ :=
  x 0 ^ 2 / 2 + x 1

/-- Definitional unfolding of `nonConstantSkewHamiltonian`. -/
lemma nonConstantSkewHamiltonian_def :
    nonConstantSkewHamiltonian = fun x : Fin 2 → ℝ ↦ x 0 ^ 2 / 2 + x 1 := rfl

/-- Evaluation formula for `nonConstantSkewHamiltonian`. -/
@[simp, grind =]
lemma nonConstantSkewHamiltonian_apply (x : Fin 2 → ℝ) :
    nonConstantSkewHamiltonian x = x 0 ^ 2 / 2 + x 1 := rfl

/-- Gradient of `nonConstantSkewHamiltonian`: `∇H(y) = (y₀, 1)` everywhere on `Fin 2 → ℝ`. -/
theorem nonConstantSkewHamiltonian_hasFDerivAt (y : Fin 2 → ℝ) :
    HasFDerivAt nonConstantSkewHamiltonian
      (∑ i : Fin 2, (![y 0, 1] : Fin 2 → ℝ) i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) y := by
  have hd0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0 ^ 2 / 2)
      (y 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) y := by
    simpa using hasFDerivAt_coord_pow_div 0 2 (by norm_num) y
  have hp1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have hadd := hd0.add hp1
  have hsum : (∑ i : Fin 2, (![y 0, 1] : Fin 2 → ℝ) i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) =
      y 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 := by
    simp [Fin.sum_univ_two]
  rw [hsum]
  exact hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ rfl)

/-- State-dependent skew-symmetric structure matrix `[[0, -x₀], [x₀, 0]]` on `Fin 2 → ℝ`. -/
@[expose] def nonConstantSkewMatrix (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 1 => -(x 0)
    | 1, 0 => x 0
    | _, _ => 0

/-- Definitional unfolding of `nonConstantSkewMatrix`. -/
lemma nonConstantSkewMatrix_def (x : Fin 2 → ℝ) :
    nonConstantSkewMatrix x = Matrix.of fun i j : Fin 2 ↦
      match i.1, j.1 with | 0, 1 => -(x 0) | 1, 0 => x 0 | _, _ => 0 := rfl

/-- Entrywise evaluation of `nonConstantSkewMatrix`. -/
@[simp, grind =]
lemma nonConstantSkewMatrix_apply (x : Fin 2 → ℝ) (i j : Fin 2) :
    nonConstantSkewMatrix x i j =
      match i.1, j.1 with | 0, 1 => -(x 0) | 1, 0 => x 0 | _, _ => 0 := rfl

/-- The state-dependent matrix `nonConstantSkewMatrix x` is skew-symmetric for every `x`. -/
theorem nonConstantSkewMatrix_transpose (x : Fin 2 → ℝ) :
    (nonConstantSkewMatrix x)ᵀ = -nonConstantSkewMatrix x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Skew-gradient vector field `f(x) = S(x) ∇H(x) = (-x₀, x₀^2)` for the non-constant
skew-matrix counterexample. -/
@[expose] def nonConstantSkewField (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-(x 0), x 0 ^ 2]

/-- Definitional unfolding of `nonConstantSkewField`. -/
lemma nonConstantSkewField_def :
    nonConstantSkewField = fun x : Fin 2 → ℝ ↦ ![-(x 0), x 0 ^ 2] := rfl

/-- First component of `nonConstantSkewField`. -/
@[simp, grind =]
lemma nonConstantSkewField_zero (x : Fin 2 → ℝ) :
    nonConstantSkewField x 0 = -(x 0) := rfl

/-- Second component of `nonConstantSkewField`. -/
@[simp, grind =]
lemma nonConstantSkewField_one (x : Fin 2 → ℝ) :
    nonConstantSkewField x 1 = x 0 ^ 2 := rfl

/-- Verification that `nonConstantSkewField x = nonConstantSkewMatrix x *ᵥ ∇H(x)`. -/
theorem nonConstantSkewField_eq_mulVec (x : Fin 2 → ℝ) :
    nonConstantSkewField x = nonConstantSkewMatrix x *ᵥ ![x 0, 1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sq]

/-- **Sharpness witness 2 (AVF step)**: for `f(x) = S(x) ∇H(x) = (-x₀, x₀^2)`,
`x = ![1, 0]`, `h = 1`, and `x' = ![1 / 3, 13 / 27]` satisfy `IsAVFStep f 1 x x'`. -/
theorem nonConstantSkewField_isAVFStep :
    IsAVFStep nonConstantSkewField 1 ![(1 : ℝ), 0] ![1 / 3, 13 / 27] := by
  have hf_cont : Continuous nonConstantSkewField := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact (continuous_apply (0 : Fin 2) (A := fun _ ↦ ℝ)).neg
    · exact (continuous_apply (0 : Fin 2) (A := fun _ ↦ ℝ)).pow 2
  have hint : IntervalIntegrable
      (fun ξ : ℝ ↦ nonConstantSkewField ((1 - ξ) • ![(1 : ℝ), 0] + ξ • ![1 / 3, 13 / 27]))
      MeasureTheory.volume 0 1 :=
    (hf_cont.comp (by fun_prop)).intervalIntegrable 0 1
  have havf0 : avfMap nonConstantSkewField ![(1 : ℝ), 0] ![1 / 3, 13 / 27] 0 = -(2 / 3) := by
    rw [avfMap_pi_apply hint 0]
    simp only [nonConstantSkewField_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, intervalIntegral.integral_neg, integral_chord_pow_one]
    norm_num
  have havf1 : avfMap nonConstantSkewField ![(1 : ℝ), 0] ![1 / 3, 13 / 27] 1 = 13 / 27 := by
    rw [avfMap_pi_apply hint 1]
    simp only [nonConstantSkewField_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, integral_chord_pow_two]
    norm_num
  rw [isAVFStep_iff, funext_iff, Fin.forall_fin_two]
  simp only [one_smul, Pi.add_apply, havf0, havf1, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> norm_num

/-- **Sharpness witness 2 (energy drift)**: along the AVF step of `nonConstantSkewField` from
`![1, 0]` to `![1 / 3, 13 / 27]`, `H x' - H x = 1 / 27`, showing that the constant-`S` hypothesis
in `IsAVFStep.matrix_hamiltonian_eq` is sharp. -/
theorem nonConstantSkew_hamiltonian_drift :
    nonConstantSkewHamiltonian ![1 / 3, 13 / 27] - nonConstantSkewHamiltonian ![1, 0] =
      (1 / 27 : ℝ) := by
  norm_num [nonConstantSkewHamiltonian_apply]

/-- **Sharpness witness 2 (non-preservation)**: `H(![1 / 3, 13 / 27]) ≠ H(![1, 0])`. -/
theorem nonConstantSkew_hamiltonian_ne :
    nonConstantSkewHamiltonian ![1 / 3, 13 / 27] ≠ nonConstantSkewHamiltonian ![1, 0] := by
  intro h
  have hd := nonConstantSkew_hamiltonian_drift
  linarith

end Witnesses

end PaperLib.NumericalAnalysis
