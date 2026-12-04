/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import TauCeti.Analysis.Fourier.Torus.Smooth

import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Dolbeault `∂̄`-Lemma for Smooth `(0, 1)`-Forms on Complex Tori

This module proves the global `∂̄`-lemma (Dolbeault decomposition in bidegree `(0, 1)`) for smooth
`(0, 1)`-forms on compact real tori equipped with a translation-invariant complex structure, and
lifts it to smooth lattice-periodic conjugate-linear `1`-forms on finite-dimensional complex normed
spaces:

1. **Unit-torus Fourier `∂̄`-lemma**: For any finite index type `d`, linear endomorphism
   `J : (d → ℝ) →ₗ[ℝ] (d → ℝ)`, and smooth `J`-antilinear `∂̄`-closed `1`-form `η` on
   `UnitAddTorus d`, there exist a smooth function `u ∈ TauCeti.UnitAddTorus.smoothFunctions d` and
   a constant `J`-antilinear linear functional `η₀ : (d → ℝ) →ₗ[ℝ] ℂ` (`η₀ (J v) = -I * η₀ v`)
   such that `η x v = η₀ v + torusDelBar J u v x`
   (`PaperLib.AlgebraicGeometry.exists_torus_delBar_eq_sub_const`).
2. **Complex vector space / lattice lift**: For a finite-dimensional complex normed space `V`, a
   full discrete lattice `Γ : Submodule ℤ V` (`[DiscreteTopology Γ] [IsZLattice ℝ Γ]`), and a
   smooth `Γ`-periodic `∂̄`-closed conjugate-linear `1`-form `η : V → (V →ₗ⋆[ℂ] ℂ)`, there exist a
   constant conjugate-linear functional `ℓ : V →ₗ⋆[ℂ] ℂ` and a smooth `Γ`-periodic function
   `u : V → ℂ` such that `η z w = ℓ w + vecDelBar u z w`
   (`PaperLib.AlgebraicGeometry.exists_eq_const_add_vecDelBar_of_periodic_closed`).
3. **Concrete witnesses**: Explicit non-constant exact `(0, 1)`-form and non-`∂̄`-closed smooth
   `1`-forms on `UnitAddTorus (Fin 2)` (with the standard complex structure `J(x₀, x₁) = (-x₁, x₀)`)
   and `UnitAddTorus (Fin 4)` witnessing joint satisfiability and nontriviality of
   `IsTorusDelBarClosed`.

## Main definitions

* `PaperLib.AlgebraicGeometry.torusDelBar`: directional `(0, 1)`-derivative
  `½ (lineDeriv f v + I * lineDeriv f (J v))` on `UnitAddTorus d`.
* `PaperLib.AlgebraicGeometry.IsTorusAntilinearForm`: pointwise `ℝ`-linearity and
  `J`-antilinearity (`η x (J v) = -I * η x v`) of a `1`-form on `UnitAddTorus d`.
* `PaperLib.AlgebraicGeometry.IsSmoothTorusOneForm`: smoothness of all constant-direction
  components of a `1`-form on `UnitAddTorus d`.
* `PaperLib.AlgebraicGeometry.IsTorusDelBarClosed`: symmetry condition
  `torusDelBar J (η · w) u = torusDelBar J (η · u) w` characterizing `∂̄ η = 0`.
* `PaperLib.AlgebraicGeometry.vecDelBar`: directional conjugate-Wirtinger derivative
  `½ (fderiv ℝ u z w + I * fderiv ℝ u z (I • w))` on a complex normed space `V`.
* `PaperLib.AlgebraicGeometry.stdTorusComplexStructure`,
  `PaperLib.AlgebraicGeometry.torusExactWitnessForm`,
  `PaperLib.AlgebraicGeometry.torusNonClosedWitnessForm`: concrete witnesses on
  `UnitAddTorus (Fin 2)` demonstrating non-constancy of exact Fourier `(0, 1)`-forms and
  nontriviality of `IsTorusDelBarClosed`.

## Main results

* `PaperLib.AlgebraicGeometry.exists_torus_delBar_eq_sub_const`: Fourier-series `∂̄`-lemma
  decomposing every smooth `J`-antilinear `∂̄`-closed `1`-form on `UnitAddTorus d` into a
  constant `J`-antilinear covector plus `torusDelBar J u`.
* `PaperLib.AlgebraicGeometry.exists_eq_const_add_vecDelBar_of_periodic_closed`: periodic
  `∂̄`-lemma for smooth `Γ`-periodic `∂̄`-closed conjugate-linear `1`-forms on `(V, Γ)`.

## References

* Ch. Birkenhake and H. Lange, *Complex Abelian Varieties*, 2nd ed., Springer, 2004, Ch. 1, §1.4.
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Ch. 0, §6 and
  Ch. 2, §6.
-/

public section

noncomputable section

open Complex ComplexConjugate UnitAddTorus
open scoped ContDiff Real

namespace PaperLib.AlgebraicGeometry

/-! ### Part 1: Unit-torus `∂̄` operator, `(0, 1)`-forms, and the Fourier `∂̄`-lemma -/

section UnitTorus

/-- The `(0, 1)` directional derivative `∂̄_J f(z)(v) = ½ (D_v f(z) + I D_{J v} f(z))` of a
complex-valued function `f` on `UnitAddTorus d` with respect to a real-linear endomorphism
`J : (d → ℝ) →ₗ[ℝ] (d → ℝ)`. -/
def torusDelBar {d : Type*} (J : (d → ℝ) →ₗ[ℝ] (d → ℝ))
    (f : UnitAddTorus d → ℂ) (v : d → ℝ) : UnitAddTorus d → ℂ :=
  fun z ↦ (1 / 2 : ℂ) *
    (UnitAddTorus.lineDeriv f v z + Complex.I * UnitAddTorus.lineDeriv f (J v) z)

/-- Definitional unfolding of `torusDelBar J f v`. -/
theorem torusDelBar_def {d : Type*} (J : (d → ℝ) →ₗ[ℝ] (d → ℝ))
    (f : UnitAddTorus d → ℂ) (v : d → ℝ) :
    torusDelBar J f v = fun z ↦ (1 / 2 : ℂ) *
      (UnitAddTorus.lineDeriv f v z + Complex.I * UnitAddTorus.lineDeriv f (J v) z) := by
  rfl

@[simp]
theorem torusDelBar_apply {d : Type*} (J : (d → ℝ) →ₗ[ℝ] (d → ℝ))
    (f : UnitAddTorus d → ℂ) (v : d → ℝ) (z : UnitAddTorus d) :
    torusDelBar J f v z = (1 / 2 : ℂ) *
      (UnitAddTorus.lineDeriv f v z + Complex.I * UnitAddTorus.lineDeriv f (J v) z) := by
  rfl

@[simp]
theorem torusDelBar_const {d : Type*} (J : (d → ℝ) →ₗ[ℝ] (d → ℝ))
    (c : ℂ) (v : d → ℝ) :
    torusDelBar J (fun _ ↦ c) v = 0 := by
  ext z
  simp [torusDelBar_apply]

@[simp]
theorem torusDelBar_zero {d : Type*} (J : (d → ℝ) →ₗ[ℝ] (d → ℝ)) (v : d → ℝ) :
    torusDelBar J 0 v = 0 :=
  torusDelBar_const J 0 v

/-- A `1`-form `η : UnitAddTorus d → (d → ℝ) → ℂ` on the unit torus is `J`-antilinear when each
pointwise covector `η x` is `ℝ`-linear and satisfies `η x (J v) = -I * η x v`. -/
def IsTorusAntilinearForm {d : Type*} (J : (d → ℝ) →ₗ[ℝ] (d → ℝ))
    (η : UnitAddTorus d → (d → ℝ) → ℂ) : Prop :=
  (∀ x, IsLinearMap ℝ (η x)) ∧ ∀ x v, η x (J v) = -Complex.I * η x v

@[grind =]
theorem isTorusAntilinearForm_iff {d : Type*} {J : (d → ℝ) →ₗ[ℝ] (d → ℝ)}
    {η : UnitAddTorus d → (d → ℝ) → ℂ} :
    IsTorusAntilinearForm J η ↔
      (∀ x, IsLinearMap ℝ (η x)) ∧ ∀ x v, η x (J v) = -Complex.I * η x v :=
  Iff.rfl

/-- Constructor for `IsTorusAntilinearForm` from explicit additivity, `ℝ`-homogeneity, and
`J`-antilinearity. -/
theorem IsTorusAntilinearForm.of_add_smul {d : Type*} {J : (d → ℝ) →ₗ[ℝ] (d → ℝ)}
    {η : UnitAddTorus d → (d → ℝ) → ℂ}
    (hadd : ∀ x u v, η x (u + v) = η x u + η x v)
    (hsmul : ∀ x (r : ℝ) v, η x (r • v) = r • η x v)
    (hJ : ∀ x v, η x (J v) = -Complex.I * η x v) :
    IsTorusAntilinearForm J η :=
  ⟨fun x ↦ ⟨hadd x, hsmul x⟩, hJ⟩

/-- Each pointwise covector `η x` of a `J`-antilinear torus `1`-form is `ℝ`-linear. -/
theorem IsTorusAntilinearForm.isLinearMap {d : Type*} {J : (d → ℝ) →ₗ[ℝ] (d → ℝ)}
    {η : UnitAddTorus d → (d → ℝ) → ℂ} (h : IsTorusAntilinearForm J η) (x : UnitAddTorus d) :
    IsLinearMap ℝ (η x) :=
  h.1 x

/-- Pointwise additivity in the direction argument of a `J`-antilinear torus `1`-form. -/
theorem IsTorusAntilinearForm.map_add {d : Type*} {J : (d → ℝ) →ₗ[ℝ] (d → ℝ)}
    {η : UnitAddTorus d → (d → ℝ) → ℂ} (h : IsTorusAntilinearForm J η)
    (x : UnitAddTorus d) (u v : d → ℝ) :
    η x (u + v) = η x u + η x v :=
  (h.1 x).map_add u v

/-- Pointwise `ℝ`-homogeneity in the direction argument of a `J`-antilinear torus `1`-form. -/
theorem IsTorusAntilinearForm.map_smul {d : Type*} {J : (d → ℝ) →ₗ[ℝ] (d → ℝ)}
    {η : UnitAddTorus d → (d → ℝ) → ℂ} (h : IsTorusAntilinearForm J η)
    (x : UnitAddTorus d) (r : ℝ) (v : d → ℝ) :
    η x (r • v) = r • η x v :=
  (h.1 x).map_smul r v

/-- Pointwise `J`-antilinearity `η x (J v) = -I * η x v`. -/
theorem IsTorusAntilinearForm.map_J {d : Type*} {J : (d → ℝ) →ₗ[ℝ] (d → ℝ)}
    {η : UnitAddTorus d → (d → ℝ) → ℂ} (h : IsTorusAntilinearForm J η)
    (x : UnitAddTorus d) (v : d → ℝ) :
    η x (J v) = -Complex.I * η x v :=
  h.2 x v

/-- A `1`-form `η : UnitAddTorus d → (d → ℝ) → ℂ` on the unit torus is smooth when every
constant-direction component `x ↦ η x v` lies in `TauCeti.UnitAddTorus.smoothFunctions d`. -/
def IsSmoothTorusOneForm {d : Type*} [Fintype d]
    (η : UnitAddTorus d → (d → ℝ) → ℂ) : Prop :=
  ∀ v, (fun x ↦ η x v) ∈ TauCeti.UnitAddTorus.smoothFunctions d

@[grind =]
theorem isSmoothTorusOneForm_iff {d : Type*} [Fintype d]
    {η : UnitAddTorus d → (d → ℝ) → ℂ} :
    IsSmoothTorusOneForm η ↔
      ∀ v, (fun x ↦ η x v) ∈ TauCeti.UnitAddTorus.smoothFunctions d :=
  Iff.rfl

/-- A `1`-form `η : UnitAddTorus d → (d → ℝ) → ℂ` on the unit torus is `∂̄`-closed with respect to
`J` when `torusDelBar J (fun x ↦ η x w) u = torusDelBar J (fun x ↦ η x u) w` for all directions
`u, w : d → ℝ`. -/
def IsTorusDelBarClosed {d : Type*} (J : (d → ℝ) →ₗ[ℝ] (d → ℝ))
    (η : UnitAddTorus d → (d → ℝ) → ℂ) : Prop :=
  ∀ u w, torusDelBar J (fun x ↦ η x w) u = torusDelBar J (fun x ↦ η x u) w

@[grind =]
theorem isTorusDelBarClosed_iff {d : Type*} {J : (d → ℝ) →ₗ[ℝ] (d → ℝ)}
    {η : UnitAddTorus d → (d → ℝ) → ℂ} :
    IsTorusDelBarClosed J η ↔
      ∀ u w, torusDelBar J (fun x ↦ η x w) u = torusDelBar J (fun x ↦ η x u) w :=
  Iff.rfl

/-- If `f` is a smooth function on `UnitAddTorus d`, then `torusDelBar J f v` is smooth for every
direction `v : d → ℝ`. -/
theorem torusDelBar_mem_smoothFunctions {d : Type*} [Fintype d] (J : (d → ℝ) →ₗ[ℝ] (d → ℝ))
    {f : UnitAddTorus d → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d) (v : d → ℝ) :
    torusDelBar J f v ∈ TauCeti.UnitAddTorus.smoothFunctions d := by
  have h1 := UnitAddTorus.lineDeriv_mem_smoothFunctions hf v
  have h2 := UnitAddTorus.lineDeriv_mem_smoothFunctions hf (J v)
  have hmem := (TauCeti.UnitAddTorus.smoothFunctions d).smul_mem (1 / 2 : ℂ)
    ((TauCeti.UnitAddTorus.smoothFunctions d).add_mem h1
      ((TauCeti.UnitAddTorus.smoothFunctions d).smul_mem Complex.I h2))
  exact hmem

/-- The exact `(0, 1)`-form `x, v ↦ torusDelBar J f v x` of a smooth function `f` is smooth. -/
theorem isSmoothTorusOneForm_torusDelBar {d : Type*} [Fintype d] (J : (d → ℝ) →ₗ[ℝ] (d → ℝ))
    {f : UnitAddTorus d → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d) :
    IsSmoothTorusOneForm (fun x v ↦ torusDelBar J f v x) :=
  fun v ↦ torusDelBar_mem_smoothFunctions J hf v

private theorem lineDeriv_add_right {d : Type*} [Fintype d] {f : UnitAddTorus d → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d) (u v : d → ℝ) (z : UnitAddTorus d) :
    UnitAddTorus.lineDeriv f (u + v) z =
      UnitAddTorus.lineDeriv f u z + UnitAddTorus.lineDeriv f v z := by
  obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  have hdiff : DifferentiableAt ℝ
      (fun y : d → ℝ ↦ f fun i ↦ (y i : UnitAddCircle)) x :=
    (TauCeti.UnitAddTorus.mem_smoothFunctions.1 hf).differentiable (by simp) x
  rw [UnitAddTorus.lineDeriv_coe x (u + v) hdiff, UnitAddTorus.lineDeriv_coe x u hdiff,
    UnitAddTorus.lineDeriv_coe x v hdiff, map_add]

private theorem lineDeriv_smul_right {d : Type*} [Fintype d] {f : UnitAddTorus d → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d) (r : ℝ) (v : d → ℝ) (z : UnitAddTorus d) :
    UnitAddTorus.lineDeriv f (r • v) z = r • UnitAddTorus.lineDeriv f v z := by
  obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  have hdiff : DifferentiableAt ℝ
      (fun y : d → ℝ ↦ f fun i ↦ (y i : UnitAddCircle)) x :=
    (TauCeti.UnitAddTorus.mem_smoothFunctions.1 hf).differentiable (by simp) x
  rw [UnitAddTorus.lineDeriv_coe x (r • v) hdiff, UnitAddTorus.lineDeriv_coe x v hdiff, map_smul]

private theorem lineDeriv_neg_right {d : Type*} [Fintype d] {f : UnitAddTorus d → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d) (v : d → ℝ) (z : UnitAddTorus d) :
    UnitAddTorus.lineDeriv f (-v) z = -UnitAddTorus.lineDeriv f v z := by
  simpa using lineDeriv_smul_right hf (-1) v z

/-- When `J² = -id` and `f` is smooth, the exact form `x, v ↦ torusDelBar J f v x` is
`J`-antilinear. -/
theorem isTorusAntilinearForm_torusDelBar {d : Type*} [Fintype d] {J : (d → ℝ) →ₗ[ℝ] (d → ℝ)}
    (hJ : J.comp J = -LinearMap.id) {f : UnitAddTorus d → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d) :
    IsTorusAntilinearForm J (fun x v ↦ torusDelBar J f v x) := by
  refine IsTorusAntilinearForm.of_add_smul (fun z u v ↦ ?_) (fun z r v ↦ ?_) (fun z v ↦ ?_)
  · simp only [torusDelBar_apply, map_add, lineDeriv_add_right hf]
    ring
  · simp only [torusDelBar_apply, map_smul, lineDeriv_smul_right hf, Complex.real_smul]
    ring
  · have hJJ : J (J v) = -v := by
      simpa using DFunLike.congr_fun hJ v
    simp only [torusDelBar_apply, hJJ, lineDeriv_neg_right hf]
    calc (1 / 2 : ℂ) * (UnitAddTorus.lineDeriv f (J v) z +
            Complex.I * -UnitAddTorus.lineDeriv f v z)
        = (-Complex.I * Complex.I) * ((1 / 2 : ℂ) * UnitAddTorus.lineDeriv f (J v) z) -
            (1 / 2 : ℂ) * Complex.I * UnitAddTorus.lineDeriv f v z := by
          rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul]
          ring
      _ = -Complex.I * ((1 / 2 : ℂ) *
            (UnitAddTorus.lineDeriv f v z + Complex.I * UnitAddTorus.lineDeriv f (J v) z)) := by
          ring

/-- Fourier symbol `π (∑ i, n_i v_i + I ∑ i, n_i (J v)_i)` of `torusDelBar J` at frequency `n`. -/
private def torusDelBarSymbol {d : Type*} [Fintype d] (J : (d → ℝ) →ₗ[ℝ] (d → ℝ))
    (n : d → ℤ) (v : d → ℝ) : ℂ :=
  Real.pi * (∑ i, (n i : ℂ) * (v i : ℂ) + Complex.I * ∑ i, (n i : ℂ) * (J v i : ℂ))

private theorem mFourierCoeff_torusDelBar {d : Type*} [Fintype d] (J : (d → ℝ) →ₗ[ℝ] (d → ℝ))
    {f : UnitAddTorus d → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d)
    (v : d → ℝ) (n : d → ℤ) :
    mFourierCoeff (torusDelBar J f v) n =
      Complex.I * torusDelBarSymbol J n v * mFourierCoeff f n := by
  have h1 := UnitAddTorus.lineDeriv_mem_smoothFunctions hf v
  have h2 := UnitAddTorus.lineDeriv_mem_smoothFunctions hf (J v)
  have heq : torusDelBar J f v =
      (1 / 2 : ℂ) • (UnitAddTorus.lineDeriv f v + Complex.I • UnitAddTorus.lineDeriv f (J v)) :=
    rfl
  rw [heq, UnitAddTorus.mFourierCoeff_smul,
    UnitAddTorus.mFourierCoeff_add (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions h1)
      (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions
        ((TauCeti.UnitAddTorus.smoothFunctions d).smul_mem Complex.I h2)),
    UnitAddTorus.mFourierCoeff_smul, UnitAddTorus.mFourierCoeff_lineDeriv hf v n,
    UnitAddTorus.mFourierCoeff_lineDeriv hf (J v) n, torusDelBarSymbol]
  simp only [smul_eq_mul]
  ring

/-- Every exact `(0, 1)`-form `x, v ↦ torusDelBar J f v x` of a smooth function `f` is
`∂̄`-closed (`∂̄ ∘ ∂̄ = 0` on smooth functions). -/
theorem isTorusDelBarClosed_torusDelBar {d : Type*} [Fintype d] (J : (d → ℝ) →ₗ[ℝ] (d → ℝ))
    {f : UnitAddTorus d → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions d) :
    IsTorusDelBarClosed J (fun x v ↦ torusDelBar J f v x) := by
  intro u w
  refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
    (torusDelBar_mem_smoothFunctions J (torusDelBar_mem_smoothFunctions J hf w) u)
    (torusDelBar_mem_smoothFunctions J (torusDelBar_mem_smoothFunctions J hf u) w) fun n ↦ ?_
  change mFourierCoeff (torusDelBar J (torusDelBar J f w) u) n =
    mFourierCoeff (torusDelBar J (torusDelBar J f u) w) n
  rw [mFourierCoeff_torusDelBar J (torusDelBar_mem_smoothFunctions J hf w) u n,
    mFourierCoeff_torusDelBar J hf w n,
    mFourierCoeff_torusDelBar J (torusDelBar_mem_smoothFunctions J hf u) w n,
    mFourierCoeff_torusDelBar J hf u n]
  ring

private theorem norm_sum_int_mul_real_le {d : Type*} [Fintype d] (n : d → ℤ) (v : d → ℝ) :
    ‖∑ i, (n i : ℂ) * (v i : ℂ)‖ ≤ Fintype.card d * ‖v‖ * ‖n‖ := by
  calc ‖∑ i, (n i : ℂ) * (v i : ℂ)‖
      ≤ ∑ _i : d, ‖n‖ * ‖v‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_mul, Complex.norm_intCast, Complex.norm_real, ← Int.norm_eq_abs]
        exact mul_le_mul (norm_le_pi_norm n i) (norm_le_pi_norm v i)
          (norm_nonneg _) (norm_nonneg _)
    _ = Fintype.card d * ‖v‖ * ‖n‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

private theorem norm_torusDelBarSymbol_le {d : Type*} [Fintype d] (J : (d → ℝ) →ₗ[ℝ] (d → ℝ))
    (n : d → ℤ) (v : d → ℝ) :
    ‖torusDelBarSymbol J n v‖ ≤ Real.pi * Fintype.card d * (‖v‖ + ‖J v‖) * ‖n‖ := by
  rw [torusDelBarSymbol, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc Real.pi * ‖∑ i, (n i : ℂ) * (v i : ℂ) + Complex.I * ∑ i, (n i : ℂ) * (J v i : ℂ)‖
      ≤ Real.pi * (‖∑ i, (n i : ℂ) * (v i : ℂ)‖ +
          ‖Complex.I * ∑ i, (n i : ℂ) * (J v i : ℂ)‖) := by
        gcongr
        exact norm_add_le _ _
    _ = Real.pi * (‖∑ i, (n i : ℂ) * (v i : ℂ)‖ +
          ‖∑ i, (n i : ℂ) * (J v i : ℂ)‖) := by
        rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ Real.pi * (Fintype.card d * ‖v‖ * ‖n‖ + Fintype.card d * ‖J v‖ * ‖n‖) := by
        gcongr
        · exact norm_sum_int_mul_real_le n v
        · exact norm_sum_int_mul_real_le n (J v)
    _ = Real.pi * Fintype.card d * (‖v‖ + ‖J v‖) * ‖n‖ := by ring

private theorem pi_sq_le_sum_norm_sq_torusDelBarSymbol {d : Type*} [Fintype d] [DecidableEq d]
    (J : (d → ℝ) →ₗ[ℝ] (d → ℝ)) {n : d → ℤ} (hn : n ≠ 0) :
    Real.pi ^ 2 ≤ ∑ k : d, ‖torusDelBarSymbol J n (Pi.single k 1)‖ ^ 2 := by
  have hsingle (k : d) : Real.pi ^ 2 * (n k : ℝ) ^ 2 ≤
      ‖torusDelBarSymbol J n (Pi.single k 1)‖ ^ 2 := by
    have hsum1 : ∑ i, (n i : ℂ) * (((Pi.single k 1 : d → ℝ) i : ℝ) : ℂ) = (n k : ℂ) := by
      rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi]) (by simp)]
      simp
    set b : ℝ := ∑ i, (n i : ℝ) * J (Pi.single k 1) i
    have hsum2 : ∑ i, (n i : ℂ) * (J (Pi.single k 1) i : ℂ) = (b : ℂ) := by
      simp [b]
    have hsym : torusDelBarSymbol J n (Pi.single k 1) =
        ((Real.pi * (n k : ℝ) : ℝ) : ℂ) + ((Real.pi * b : ℝ) : ℂ) * Complex.I := by
      rw [torusDelBarSymbol, hsum1, hsum2]
      push_cast
      ring
    rw [← Complex.normSq_eq_norm_sq, hsym]
    have hre : (((Real.pi * (n k : ℝ) : ℝ) : ℂ) + ((Real.pi * b : ℝ) : ℂ) * Complex.I).re =
        Real.pi * (n k : ℝ) := by simp
    have him : (((Real.pi * (n k : ℝ) : ℝ) : ℂ) + ((Real.pi * b : ℝ) : ℂ) * Complex.I).im =
        Real.pi * b := by simp
    rw [Complex.normSq_apply, hre, him]
    nlinarith [sq_nonneg (Real.pi * b)]
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 hn
  have hk₀_abs : (1 : ℝ) ≤ |(n k₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hk₀
  have hk₀_sq : (1 : ℝ) ≤ (n k₀ : ℝ) ^ 2 := by nlinarith [sq_abs (n k₀ : ℝ)]
  calc Real.pi ^ 2 ≤ Real.pi ^ 2 * (n k₀ : ℝ) ^ 2 := by
        nlinarith [sq_nonneg Real.pi]
    _ ≤ ‖torusDelBarSymbol J n (Pi.single k₀ 1)‖ ^ 2 := hsingle k₀
    _ ≤ ∑ k : d, ‖torusDelBarSymbol J n (Pi.single k 1)‖ ^ 2 :=
        Finset.single_le_sum (f := fun k : d ↦ ‖torusDelBarSymbol J n (Pi.single k 1)‖ ^ 2)
          (fun k _ ↦ sq_nonneg _) (Finset.mem_univ k₀)

/-- **Unit-torus Fourier `∂̄`-lemma.** Every smooth `J`-antilinear `∂̄`-closed `1`-form `η` on
`UnitAddTorus d` decomposes into a constant `J`-antilinear covector `η₀ : (d → ℝ) →ₗ[ℝ] ℂ` plus
`torusDelBar J u` for some smooth function `u ∈ TauCeti.UnitAddTorus.smoothFunctions d`. -/
theorem exists_torus_delBar_eq_sub_const {d : Type*} [Fintype d]
    {J : (d → ℝ) →ₗ[ℝ] (d → ℝ)} {η : UnitAddTorus d → (d → ℝ) → ℂ}
    (hSmooth : IsSmoothTorusOneForm η) (hAnti : IsTorusAntilinearForm J η)
    (hClosed : IsTorusDelBarClosed J η) :
    ∃ u ∈ TauCeti.UnitAddTorus.smoothFunctions d,
      ∃ η₀ : (d → ℝ) →ₗ[ℝ] ℂ, (∀ v, η₀ (J v) = -Complex.I * η₀ v) ∧
        ∀ x v, η x v = η₀ v + torusDelBar J u v x := by
  classical
  set e : d → d → ℝ := fun k ↦ Pi.single k 1
  set S : (d → ℤ) → ℝ := fun n ↦ ∑ k : d, ‖torusDelBarSymbol J n (e k)‖ ^ 2
  set c : (d → ℤ) → ℂ := fun n ↦
    if n = 0 then 0
    else (∑ k : d, conj (torusDelBarSymbol J n (e k)) *
      mFourierCoeff (fun x ↦ η x (e k)) n) / (Complex.I * (S n : ℂ))
  -- Pointwise norm estimate on the Fourier multiplier `c n`.
  have hc_le (n : d → ℤ) : ‖c n‖ ≤
      ∑ k : d, (Real.pi * Fintype.card d * (‖e k‖ + ‖J (e k)‖) / Real.pi ^ 2) *
        (‖n‖ * ‖mFourierCoeff (fun x ↦ η x (e k)) n‖) := by
    by_cases hn : n = 0
    · simp only [c, hn, ↓reduceIte, norm_zero]
      exact Finset.sum_nonneg fun k _ ↦ by positivity
    · have hS_ge : Real.pi ^ 2 ≤ S n := pi_sq_le_sum_norm_sq_torusDelBarSymbol J hn
      have hS_pos : 0 < S n := lt_of_lt_of_le (sq_pos_of_pos Real.pi_pos) hS_ge
      simp only [c, hn, ↓reduceIte]
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hS_pos]
      calc ‖∑ k : d, conj (torusDelBarSymbol J n (e k)) *
              mFourierCoeff (fun x ↦ η x (e k)) n‖ / S n
          ≤ (∑ k : d, ‖torusDelBarSymbol J n (e k)‖ *
              ‖mFourierCoeff (fun x ↦ η x (e k)) n‖) / Real.pi ^ 2 := by
            refine div_le_div₀ (Finset.sum_nonneg fun k _ ↦ by positivity) ?_
              (sq_pos_of_pos Real.pi_pos) hS_ge
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            rw [norm_mul, RCLike.norm_conj]
        _ ≤ (∑ k : d, (Real.pi * Fintype.card d * (‖e k‖ + ‖J (e k)‖) * ‖n‖) *
              ‖mFourierCoeff (fun x ↦ η x (e k)) n‖) / Real.pi ^ 2 := by
            gcongr with k
            exact norm_torusDelBarSymbol_le J n (e k)
        _ = ∑ k : d, (Real.pi * Fintype.card d * (‖e k‖ + ‖J (e k)‖) / Real.pi ^ 2) *
              (‖n‖ * ‖mFourierCoeff (fun x ↦ η x (e k)) n‖) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
  -- Rapid decay: `‖n‖ ^ m * ‖c n‖` is summable (and bounded) for every `m : ℕ`.
  have hc_sum (m : ℕ) : Summable fun n ↦ ‖c n‖ * ‖n‖ ^ m := by
    have hmaj : Summable fun n : d → ℤ ↦ ∑ k : d,
        (Real.pi * Fintype.card d * (‖e k‖ + ‖J (e k)‖) / Real.pi ^ 2) *
          (‖n‖ ^ (m + 1) * ‖mFourierCoeff (fun x ↦ η x (e k)) n‖) := by
      refine summable_sum fun k _ ↦ ?_
      refine (TauCeti.UnitAddTorus.summable_pow_mul_norm_mFourierCoeff
        (j := m + 1) (k := Fintype.card d + (m + 1) + 1) (by omega) ?_).mul_left _
      exact (TauCeti.UnitAddTorus.mem_smoothFunctions.1 (hSmooth (e k))).of_le
        (WithTop.coe_le_coe.2 le_top)
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hmaj
    calc ‖c n‖ * ‖n‖ ^ m
        ≤ (∑ k : d, (Real.pi * Fintype.card d * (‖e k‖ + ‖J (e k)‖) / Real.pi ^ 2) *
            (‖n‖ * ‖mFourierCoeff (fun x ↦ η x (e k)) n‖)) * ‖n‖ ^ m :=
          mul_le_mul_of_nonneg_right (hc_le n) (by positivity)
      _ = ∑ k : d, (Real.pi * Fintype.card d * (‖e k‖ + ‖J (e k)‖) / Real.pi ^ 2) *
            (‖n‖ ^ (m + 1) * ‖mFourierCoeff (fun x ↦ η x (e k)) n‖) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
  set u : UnitAddTorus d → ℂ := fun z ↦ ∑' n, c n • mFourier n z
  have hu : u ∈ TauCeti.UnitAddTorus.smoothFunctions d :=
    TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions hc_sum
  have hu_coeff (n : d → ℤ) : mFourierCoeff u n = c n :=
    TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier (by simpa using hc_sum 0) n
  -- Compatibility of Fourier modes from `∂̄`-closedness of `η`.
  have hcompat (n : d → ℤ) (v w : d → ℝ) :
      torusDelBarSymbol J n v * mFourierCoeff (fun x ↦ η x w) n =
        torusDelBarSymbol J n w * mFourierCoeff (fun x ↦ η x v) n := by
    have h := congrArg (fun g ↦ mFourierCoeff g n) (hClosed v w)
    rw [mFourierCoeff_torusDelBar J (hSmooth w) v n,
      mFourierCoeff_torusDelBar J (hSmooth v) w n] at h
    exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination h)
  -- For `n ≠ 0`, `I * torusDelBarSymbol J n w * c n` recovers the `n`-th mode of `η · w`.
  have hmode_ne {n : d → ℤ} (hn : n ≠ 0) (w : d → ℝ) :
      Complex.I * torusDelBarSymbol J n w * c n = mFourierCoeff (fun x ↦ η x w) n := by
    have hS_pos : 0 < S n :=
      lt_of_lt_of_le (sq_pos_of_pos Real.pi_pos) (pi_sq_le_sum_norm_sq_torusDelBarSymbol J hn)
    have hS_ne : (S n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hS_pos.ne'
    simp only [c, hn, ↓reduceIte]
    have hnum : ∑ k : d, conj (torusDelBarSymbol J n (e k)) *
        (torusDelBarSymbol J n w * mFourierCoeff (fun x ↦ η x (e k)) n) =
        (S n : ℂ) * mFourierCoeff (fun x ↦ η x w) n := by
      calc ∑ k : d, conj (torusDelBarSymbol J n (e k)) *
              (torusDelBarSymbol J n w * mFourierCoeff (fun x ↦ η x (e k)) n)
          = ∑ k : d, (conj (torusDelBarSymbol J n (e k)) * torusDelBarSymbol J n (e k)) *
              mFourierCoeff (fun x ↦ η x w) n := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← hcompat n (e k) w]
            ring
        _ = (∑ k : d, conj (torusDelBarSymbol J n (e k)) * torusDelBarSymbol J n (e k)) *
              mFourierCoeff (fun x ↦ η x w) n := (Finset.sum_mul _ _ _).symm
        _ = (S n : ℂ) * mFourierCoeff (fun x ↦ η x w) n := by
            congr 1
            simp only [S, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    calc Complex.I * torusDelBarSymbol J n w *
            ((∑ k : d, conj (torusDelBarSymbol J n (e k)) *
              mFourierCoeff (fun x ↦ η x (e k)) n) / (Complex.I * (S n : ℂ)))
        = (Complex.I * (∑ k : d, conj (torusDelBarSymbol J n (e k)) *
            (torusDelBarSymbol J n w * mFourierCoeff (fun x ↦ η x (e k)) n))) /
            (Complex.I * (S n : ℂ)) := by
          rw [← mul_div_assoc, Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      _ = (Complex.I * ((S n : ℂ) * mFourierCoeff (fun x ↦ η x w) n)) /
            (Complex.I * (S n : ℂ)) := by rw [hnum]
      _ = mFourierCoeff (fun x ↦ η x w) n := by
          rw [← mul_assoc]
          exact mul_div_cancel_left₀ _ (mul_ne_zero Complex.I_ne_zero hS_ne)
  -- Zero-mode constant `J`-antilinear covector `η₀`.
  let η₀ : (d → ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun v ↦ mFourierCoeff (fun x ↦ η x v) 0
      map_add' := fun v w ↦ by
        have heq : (fun x ↦ η x (v + w)) = (fun x ↦ η x v) + (fun x ↦ η x w) :=
          funext fun x ↦ hAnti.map_add x v w
        rw [heq]
        exact UnitAddTorus.mFourierCoeff_add
          (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions (hSmooth v))
          (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions (hSmooth w)) 0
      map_smul' := fun r v ↦ by
        have heq : (fun x ↦ η x (r • v)) = (r : ℂ) • (fun x ↦ η x v) :=
          funext fun x ↦ by simp [hAnti.map_smul x r v, Complex.real_smul]
        rw [heq, UnitAddTorus.mFourierCoeff_smul]
        simp [Complex.real_smul] }
  have hη₀_J (v : d → ℝ) : η₀ (J v) = -Complex.I * η₀ v := by
    have heq : (fun x ↦ η x (J v)) = (-Complex.I) • (fun x ↦ η x v) :=
      funext fun x ↦ hAnti.map_J x v
    change mFourierCoeff (fun x ↦ η x (J v)) 0 = -Complex.I * mFourierCoeff (fun x ↦ η x v) 0
    rw [heq, UnitAddTorus.mFourierCoeff_smul, smul_eq_mul]
  refine ⟨u, hu, η₀, hη₀_J, fun x w ↦ ?_⟩
  -- Identify `η · w` and `η₀ w + torusDelBar J u w ·` by matching all Fourier coefficients.
  have hconst_mem : (fun _ : UnitAddTorus d ↦ η₀ w) ∈ TauCeti.UnitAddTorus.smoothFunctions d := by
    have h0 := (TauCeti.UnitAddTorus.smoothFunctions d).smul_mem (η₀ w)
      (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions (0 : d → ℤ))
    convert h0 using 1
    ext z
    simp [mFourier_zero]
  have hsum_mem : (fun z ↦ η₀ w + torusDelBar J u w z) ∈
      TauCeti.UnitAddTorus.smoothFunctions d :=
    (TauCeti.UnitAddTorus.smoothFunctions d).add_mem hconst_mem
      (torusDelBar_mem_smoothFunctions J hu w)
  refine congrFun (TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq (hSmooth w) hsum_mem fun n ↦ ?_) x
  have hconst_eq : (fun _ : UnitAddTorus d ↦ η₀ w) = η₀ w • ⇑(mFourier (0 : d → ℤ)) := by
    ext z
    simp [mFourier_zero]
  have hrhs : mFourierCoeff (fun z ↦ η₀ w + torusDelBar J u w z) n =
      mFourierCoeff (fun _ : UnitAddTorus d ↦ η₀ w) n +
        mFourierCoeff (torusDelBar J u w) n :=
    UnitAddTorus.mFourierCoeff_add
      (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions hconst_mem)
      (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions
        (torusDelBar_mem_smoothFunctions J hu w)) n
  rw [hrhs, hconst_eq, UnitAddTorus.mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier,
    mFourierCoeff_torusDelBar J hu w n, hu_coeff n]
  by_cases hn : n = 0
  · subst hn
    simp [η₀, torusDelBarSymbol]
  · simp [hn, hmode_ne hn w]

end UnitTorus

/-! ### Part 2: Complex vector space / lattice lift `∂̄`-lemma -/

section VectorSpace

/-- The conjugate-Wirtinger `(0, 1)` directional derivative
`∂̄ u(z)(w) = ½ (D u(z)(w) + I D u(z)(I • w))` of `u : V → ℂ` on a complex normed space `V`. -/
def vecDelBar {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (u : V → ℂ) (z w : V) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ u z w + Complex.I * fderiv ℝ u z (Complex.I • w))

/-- Definitional unfolding of `vecDelBar u z w`. -/
theorem vecDelBar_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (u : V → ℂ) (z w : V) :
    vecDelBar u z w =
      (1 / 2 : ℂ) * (fderiv ℝ u z w + Complex.I * fderiv ℝ u z (Complex.I • w)) := by
  rfl

@[simp]
theorem vecDelBar_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (c : ℂ) (z w : V) :
    vecDelBar (fun _ ↦ c) z w = 0 := by
  simp [vecDelBar]

@[simp]
theorem vecDelBar_zero_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (u : V → ℂ) (z : V) :
    vecDelBar u z 0 = 0 := by
  simp [vecDelBar]

/-- `vecDelBar u z` is additive in the direction vector `w`. -/
theorem vecDelBar_add_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (u : V → ℂ) (z w₁ w₂ : V) :
    vecDelBar u z (w₁ + w₂) = vecDelBar u z w₁ + vecDelBar u z w₂ := by
  simp only [vecDelBar, smul_add, map_add]
  ring

/-- `vecDelBar u z` is conjugate-linear over `ℂ` in the direction vector `w`. -/
theorem vecDelBar_smul_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (u : V → ℂ) (z : V) (c : ℂ) (w : V) :
    vecDelBar u z (c • w) = conj c * vecDelBar u z w := by
  have hcw : c • w = c.re • w + c.im • (Complex.I • w) := by
    rw [← Complex.coe_smul c.re, ← Complex.coe_smul c.im, smul_smul, ← add_smul,
      Complex.re_add_im]
  have hIcw : Complex.I • (c • w) = (-c.im) • w + c.re • (Complex.I • w) := by
    rw [hcw, smul_add, smul_comm Complex.I c.re, smul_comm Complex.I c.im, smul_smul,
      Complex.I_mul_I, neg_one_smul, smul_neg, neg_smul, add_comm]
  have hconj : conj c = (c.re : ℂ) - (c.im : ℂ) * Complex.I :=
    Complex.ext (by simp) (by simp)
  rw [vecDelBar, hIcw, hcw]
  simp only [map_add, map_smul, Complex.real_smul, Complex.ofReal_neg]
  rw [vecDelBar, hconj]
  calc (1 / 2 : ℂ) * ((c.re : ℂ) * (fderiv ℝ u z) w + (c.im : ℂ) * (fderiv ℝ u z) (Complex.I • w) +
          Complex.I * (-(c.im : ℂ) * (fderiv ℝ u z) w +
            (c.re : ℂ) * (fderiv ℝ u z) (Complex.I • w)))
      = ((c.re : ℂ) - (c.im : ℂ) * Complex.I) * ((1 / 2 : ℂ) * (fderiv ℝ u z) w) +
          ((c.re : ℂ) * Complex.I - (c.im : ℂ) * (Complex.I * Complex.I)) *
            ((1 / 2 : ℂ) * (fderiv ℝ u z) (Complex.I • w)) := by
        rw [Complex.I_mul_I]
        ring
    _ = ((c.re : ℂ) - (c.im : ℂ) * Complex.I) *
          ((1 / 2 : ℂ) * ((fderiv ℝ u z) w + Complex.I * (fderiv ℝ u z) (Complex.I • w))) := by
        ring

private theorem vecDelBar_comp_torus {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [Fintype ι] (e : V ≃L[ℝ] (ι → ℝ)) (J : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hJ : ∀ w : V, J (e w) = e (Complex.I • w))
    {f : UnitAddTorus ι → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions ι) (z w : V) :
    vecDelBar (fun y ↦ f fun i ↦ (e y i : UnitAddCircle)) z w =
      torusDelBar J f (e w) (fun i ↦ (e z i : UnitAddCircle)) := by
  set F : (ι → ℝ) → ℂ := fun x ↦ f fun i ↦ (x i : UnitAddCircle)
  have hF : ContDiff ℝ ∞ F := TauCeti.UnitAddTorus.mem_smoothFunctions.1 hf
  have hfderiv (v : V) :
      fderiv ℝ (F ∘ e) z v = UnitAddTorus.lineDeriv f (e v) (fun i ↦ (e z i : UnitAddCircle)) := by
    have hdiff : DifferentiableAt ℝ F (e z) := hF.differentiable (by simp) (e z)
    rw [fderiv_comp z hdiff e.differentiableAt, ContinuousLinearEquiv.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      UnitAddTorus.lineDeriv_coe (e z) (e v) hdiff]
  change (1 / 2 : ℂ) * (fderiv ℝ (F ∘ e) z w + Complex.I * fderiv ℝ (F ∘ e) z (Complex.I • w)) = _
  rw [hfderiv w, hfderiv (Complex.I • w), ← hJ w, torusDelBar_apply]

/-- **Periodic `∂̄`-lemma on a complex vector space with a full lattice.** Let `Γ` be a full
discrete lattice in a finite-dimensional complex normed space `V`, and let `η : V → (V →ₗ⋆[ℂ] ℂ)`
be a smooth, `Γ`-periodic, `∂̄`-closed conjugate-linear `1`-form. Then there exist a constant
conjugate-linear functional `ℓ : V →ₗ⋆[ℂ] ℂ` and a smooth `Γ`-periodic function `u : V → ℂ` such
that `η z w = ℓ w + vecDelBar u z w` for all `z, w : V`. -/
theorem exists_eq_const_add_vecDelBar_of_periodic_closed
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
    {Γ : Submodule ℤ V} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {η : V → V →ₗ⋆[ℂ] ℂ}
    (hSmooth : ∀ w, ContDiff ℝ ∞ fun z ↦ η z w)
    (hPer : ∀ z, ∀ γ ∈ Γ, η (z + γ) = η z)
    (hClosed : ∀ z u w, vecDelBar (fun y ↦ η y w) z u = vecDelBar (fun y ↦ η y u) z w) :
    ∃ (ℓ : V →ₗ⋆[ℂ] ℂ) (u : V → ℂ),
      ContDiff ℝ ∞ u ∧ (∀ z, ∀ γ ∈ Γ, u (z + γ) = u z) ∧
        ∀ z w, η z w = ℓ w + vecDelBar u z w := by
  obtain ⟨ι, _, _, bR, hbR⟩ := ZLattice.exists_basis_span_eq ℝ Γ
  let e : V ≃L[ℝ] (ι → ℝ) := bR.equivFun.toContinuousLinearEquiv
  -- Characterization of lattice elements in coordinates of `bR`.
  have hmem_int (m : ι → ℤ) : e.symm (fun i ↦ (m i : ℝ)) ∈ Γ := by
    rw [← hbR, (bR.mem_span_iff_repr_mem ℤ _)]
    intro i
    have hrepr : bR.repr (bR.equivFun.symm (fun j ↦ (m j : ℝ))) i = (m i : ℝ) := by
      rw [← bR.equivFun_apply, LinearEquiv.apply_symm_apply]
    exact ⟨m i, hrepr.symm⟩
  have hint_of_mem {γ : V} (hγ : γ ∈ Γ) : ∃ m : ι → ℤ, e γ = fun i ↦ (m i : ℝ) := by
    rw [← hbR] at hγ
    choose m hm using (bR.mem_span_iff_repr_mem ℤ γ).1 hγ
    exact ⟨m, funext fun i ↦ (hm i).symm⟩
  -- Transport multiplication by `I` on `V` to `J : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)`.
  let J : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun v ↦ e (Complex.I • e.symm v)
      map_add' := fun v₁ v₂ ↦ by simp [smul_add]
      map_smul' := fun r v ↦ by
        simp only [map_smul, RingHom.id_apply]
        rw [smul_comm Complex.I r, map_smul] }
  have hJe (w : V) : J (e w) = e (Complex.I • w) := by simp [J]
  have heJ (v : ι → ℝ) : e.symm (J v) = Complex.I • e.symm v := by simp [J]
  -- Descend `η` along the open quotient `(ι → ℝ) → UnitAddTorus ι`.
  let ηT : UnitAddTorus ι → (ι → ℝ) → ℂ :=
    fun q v ↦ η (e.symm fun i ↦ (q i).out) (e.symm v)
  have hηT_coe (x v : ι → ℝ) :
      ηT (fun i ↦ (x i : UnitAddCircle)) v = η (e.symm x) (e.symm v) := by
    have hq : ((fun i ↦ (((x i : UnitAddCircle).out : ℝ) : UnitAddCircle)) : UnitAddTorus ι) =
        fun i ↦ (x i : UnitAddCircle) := by
      ext i
      simp
    obtain ⟨m, hm⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.1 hq.symm
    dsimp only [ηT]
    rw [hm, map_add, hPer (e.symm x) _ (hmem_int m)]
  have hηT_z (z : V) (v : ι → ℝ) :
      ηT (fun i ↦ (e z i : UnitAddCircle)) v = η z (e.symm v) := by
    rw [hηT_coe, e.symm_apply_apply]
  -- Verify the three hypotheses of `exists_torus_delBar_eq_sub_const`.
  have hTSmooth : IsSmoothTorusOneForm ηT := by
    intro v
    rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
    have hcomp : (fun x : ι → ℝ ↦ ηT (fun i ↦ (x i : UnitAddCircle)) v) =
        (fun y ↦ η y (e.symm v)) ∘ e.symm :=
      funext fun x ↦ hηT_coe x v
    rw [hcomp]
    exact (hSmooth (e.symm v)).comp e.symm.contDiff
  have hTAnti : IsTorusAntilinearForm J ηT := by
    refine IsTorusAntilinearForm.of_add_smul (fun q v₁ v₂ ↦ ?_) (fun q r v ↦ ?_) (fun q v ↦ ?_)
    · simp [ηT, map_add]
    · dsimp only [ηT]
      rw [map_smul, ← Complex.coe_smul r (e.symm v), map_smulₛₗ, conj_ofReal, Complex.real_smul,
        smul_eq_mul]
    · simp [ηT, heJ, map_smulₛₗ, conj_I, smul_eq_mul]
  have hTClosed : IsTorusDelBarClosed J ηT := by
    intro v₁ v₂
    ext q
    obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe q
    set z : V := e.symm x
    have hez : e z = x := e.apply_symm_apply x
    rw [← hez]
    have h1 := vecDelBar_comp_torus e J hJe (hTSmooth v₂) z (e.symm v₁)
    have h2 := vecDelBar_comp_torus e J hJe (hTSmooth v₁) z (e.symm v₂)
    simp only [hηT_z, e.apply_symm_apply] at h1 h2
    rw [← h1, ← h2, hClosed z (e.symm v₁) (e.symm v₂)]
  -- Solve the `∂̄`-equation on `UnitAddTorus ι` and pull back to `V`.
  obtain ⟨uT, huT, η₀, hη₀_J, hηT_eq⟩ :=
    exists_torus_delBar_eq_sub_const hTSmooth hTAnti hTClosed
  let u : V → ℂ := fun z ↦ uT fun i ↦ (e z i : UnitAddCircle)
  have hu_smooth : ContDiff ℝ ∞ u :=
    (TauCeti.UnitAddTorus.mem_smoothFunctions.1 huT).comp e.contDiff
  have hu_per (z : V) (γ : V) (hγ : γ ∈ Γ) : u (z + γ) = u z := by
    obtain ⟨m, hm⟩ := hint_of_mem hγ
    have hq : ((fun i ↦ (e (z + γ) i : UnitAddCircle)) : UnitAddTorus ι) =
        fun i ↦ (e z i : UnitAddCircle) := by
      rw [map_add, hm]
      exact (TauCeti.UnitAddTorus.coe_eq_coe_iff.2 ⟨m, rfl⟩).symm
    exact congrArg uT hq
  let ℓ : V →ₗ⋆[ℂ] ℂ :=
    { toFun := fun w ↦ η₀ (e w)
      map_add' := fun w₁ w₂ ↦ by simp
      map_smul' := fun c w ↦ by
        have hcw : c • w = c.re • w + c.im • (Complex.I • w) := by
          rw [← Complex.coe_smul c.re, ← Complex.coe_smul c.im, smul_smul, ← add_smul,
            Complex.re_add_im]
        have hconj : conj c = (c.re : ℂ) - (c.im : ℂ) * Complex.I :=
          Complex.ext (by simp) (by simp)
        rw [hcw, map_add, map_smul, map_smul, ← hJe w, map_add, map_smul, map_smul, hη₀_J (e w),
          Complex.real_smul, Complex.real_smul, hconj]
        simp only [smul_eq_mul]
        ring }
  refine ⟨ℓ, u, hu_smooth, hu_per, fun z w ↦ ?_⟩
  have hpull := vecDelBar_comp_torus e J hJe huT z w
  calc η z w
      = ηT (fun i ↦ (e z i : UnitAddCircle)) (e w) := by
        rw [hηT_z, e.symm_apply_apply]
    _ = η₀ (e w) + torusDelBar J uT (e w) (fun i ↦ (e z i : UnitAddCircle)) :=
        hηT_eq _ (e w)
    _ = ℓ w + vecDelBar u z w := by
        rw [← hpull]
        rfl

end VectorSpace

/-! ### Part 3: Concrete witnesses on `UnitAddTorus (Fin 2)` and `UnitAddTorus (Fin 4)` -/

section Witness

/-- The standard complex structure `J(x₀, x₁) = (-x₁, x₀)` on `Fin 2 → ℝ`. -/
def stdTorusComplexStructure : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x
    | 0 => -x 1
    | 1 => x 0
  map_add' x y := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' r x := by
    ext i
    fin_cases i <;> simp

@[simp]
theorem stdTorusComplexStructure_apply_zero (x : Fin 2 → ℝ) :
    stdTorusComplexStructure x 0 = -x 1 := by
  rfl

@[simp]
theorem stdTorusComplexStructure_apply_one (x : Fin 2 → ℝ) :
    stdTorusComplexStructure x 1 = x 0 := by
  rfl

@[simp]
theorem stdTorusComplexStructure_comp_self :
    stdTorusComplexStructure.comp stdTorusComplexStructure = -LinearMap.id := by
  refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
  fin_cases i <;> simp

/-- Fundamental frequency `(1, 0) : Fin 2 → ℤ` on `UnitAddTorus (Fin 2)`. -/
def torusModeOneZero : Fin 2 → ℤ
  | 0 => 1
  | 1 => 0

@[simp]
theorem torusModeOneZero_zero : torusModeOneZero 0 = 1 := by rfl

@[simp]
theorem torusModeOneZero_one : torusModeOneZero 1 = 0 := by rfl

/-- Non-constant exact smooth `(0, 1)`-form
`torusDelBar stdTorusComplexStructure (mFourier (fun | 0 => 1 | 1 => 0))` on
`UnitAddTorus (Fin 2)`. -/
def torusExactWitnessForm (x : UnitAddTorus (Fin 2)) (v : Fin 2 → ℝ) : ℂ :=
  torusDelBar stdTorusComplexStructure (mFourier torusModeOneZero) v x

@[simp]
theorem torusExactWitnessForm_apply (x : UnitAddTorus (Fin 2)) (v : Fin 2 → ℝ) :
    torusExactWitnessForm x v =
      torusDelBar stdTorusComplexStructure (mFourier torusModeOneZero) v x := by
  rfl

/-- `torusExactWitnessForm` is a smooth `1`-form on `UnitAddTorus (Fin 2)`. -/
theorem isSmoothTorusOneForm_torusExactWitnessForm :
    IsSmoothTorusOneForm torusExactWitnessForm :=
  isSmoothTorusOneForm_torusDelBar stdTorusComplexStructure
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions torusModeOneZero)

/-- `torusExactWitnessForm` is `stdTorusComplexStructure`-antilinear. -/
theorem isTorusAntilinearForm_torusExactWitnessForm :
    IsTorusAntilinearForm stdTorusComplexStructure torusExactWitnessForm :=
  isTorusAntilinearForm_torusDelBar stdTorusComplexStructure_comp_self
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions torusModeOneZero)

/-- `torusExactWitnessForm` is `∂̄`-closed with respect to `stdTorusComplexStructure`. -/
theorem isTorusDelBarClosed_torusExactWitnessForm :
    IsTorusDelBarClosed stdTorusComplexStructure torusExactWitnessForm :=
  isTorusDelBarClosed_torusDelBar stdTorusComplexStructure
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions torusModeOneZero)

/-- `torusExactWitnessForm` is genuinely non-constant on `UnitAddTorus (Fin 2)`: its `(1, 0)`
Fourier mode along `(1, 0)` equals `I * π ≠ 0`, so it takes distinct values on the torus. -/
theorem exists_ne_torusExactWitnessForm :
    ∃ x y : UnitAddTorus (Fin 2),
      torusExactWitnessForm x (Pi.single 0 1) ≠ torusExactWitnessForm y (Pi.single 0 1) := by
  by_contra hconst
  push Not at hconst
  set c₀ : ℂ := torusExactWitnessForm 0 (Pi.single 0 1)
  have hfun : (fun x ↦ torusExactWitnessForm x (Pi.single 0 1)) =
      c₀ • ⇑(mFourier (0 : Fin 2 → ℤ)) := by
    ext x
    rw [hconst x 0, Pi.smul_apply, mFourier_zero, ContinuousMap.one_apply, smul_eq_mul, mul_one]
  have hmode := congrArg (fun g ↦ mFourierCoeff g torusModeOneZero) hfun
  have hne : torusModeOneZero ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0
    simp at this
  rw [UnitAddTorus.mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier,
    Pi.single_eq_of_ne hne, smul_zero] at hmode
  change mFourierCoeff
    (torusDelBar stdTorusComplexStructure (mFourier torusModeOneZero) (Pi.single 0 1))
    torusModeOneZero = 0 at hmode
  rw [mFourierCoeff_torusDelBar stdTorusComplexStructure
      (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions torusModeOneZero)
      (Pi.single 0 1) torusModeOneZero,
    TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_eq_same, mul_one,
    torusDelBarSymbol, Fin.sum_univ_two, Fin.sum_univ_two] at hmode
  simp only [torusModeOneZero_zero, torusModeOneZero_one, Int.cast_one, Int.cast_zero,
    Pi.single_eq_same, Complex.ofReal_one, zero_mul, add_zero, one_mul,
    stdTorusComplexStructure_apply_zero, Pi.single_eq_of_ne one_ne_zero, neg_zero,
    Complex.ofReal_zero, mul_zero] at hmode
  rw [mul_one] at hmode
  have hpi : Complex.I * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  exact hpi hmode

/-- Smooth non-`∂̄`-closed `1`-form `(x, v) ↦ mFourier (1, 0) x * v₀` on `UnitAddTorus (Fin 2)`,
witnessing that `IsTorusDelBarClosed` is nontrivial. -/
def torusNonClosedWitnessForm (x : UnitAddTorus (Fin 2)) (v : Fin 2 → ℝ) : ℂ :=
  mFourier torusModeOneZero x * (v 0 : ℂ)

@[simp]
theorem torusNonClosedWitnessForm_apply (x : UnitAddTorus (Fin 2)) (v : Fin 2 → ℝ) :
    torusNonClosedWitnessForm x v = mFourier torusModeOneZero x * (v 0 : ℂ) := by
  rfl

/-- `torusNonClosedWitnessForm` is a smooth `1`-form on `UnitAddTorus (Fin 2)`. -/
theorem isSmoothTorusOneForm_torusNonClosedWitnessForm :
    IsSmoothTorusOneForm torusNonClosedWitnessForm := by
  intro v
  have h := (TauCeti.UnitAddTorus.smoothFunctions (Fin 2)).smul_mem (v 0 : ℂ)
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions torusModeOneZero)
  have heq : (fun x ↦ torusNonClosedWitnessForm x v) =
      (v 0 : ℂ) • ⇑(mFourier torusModeOneZero) := by
    ext x
    simp [mul_comm]
  rwa [heq]

/-- `torusNonClosedWitnessForm` is not `∂̄`-closed with respect to `stdTorusComplexStructure`. -/
theorem not_isTorusDelBarClosed_torusNonClosedWitnessForm :
    ¬ IsTorusDelBarClosed stdTorusComplexStructure torusNonClosedWitnessForm := by
  intro hclosed
  have h := congrArg (fun g ↦ mFourierCoeff g torusModeOneZero)
    (hclosed (Pi.single 1 1) (Pi.single 0 1))
  have hw0 : (fun x ↦ torusNonClosedWitnessForm x (Pi.single 0 1)) =
      ⇑(mFourier torusModeOneZero) := by
    ext x
    simp
  have hw1 : (fun x ↦ torusNonClosedWitnessForm x (Pi.single 1 1)) = 0 := by
    ext x
    simp
  rw [hw0, hw1, torusDelBar_zero,
    mFourierCoeff_torusDelBar stdTorusComplexStructure
      (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions torusModeOneZero)
      (Pi.single 1 1) torusModeOneZero,
    TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_eq_same, mul_one] at h
  have hrhs : mFourierCoeff (0 : UnitAddTorus (Fin 2) → ℂ) torusModeOneZero = 0 := by
    simpa using UnitAddTorus.mFourierCoeff_smul (0 : ℂ)
      (0 : UnitAddTorus (Fin 2) → ℂ) torusModeOneZero
  rw [hrhs, torusDelBarSymbol, Fin.sum_univ_two, Fin.sum_univ_two] at h
  simp only [torusModeOneZero_zero, torusModeOneZero_one, Int.cast_one, Int.cast_zero,
    Pi.single_eq_of_ne zero_ne_one, Complex.ofReal_zero, mul_zero, zero_mul, add_zero,
    stdTorusComplexStructure_apply_zero, Pi.single_eq_same, one_mul, Complex.ofReal_neg,
    Complex.ofReal_one] at h
  have hsimp : Complex.I * (↑Real.pi * (Complex.I * -1)) = (Real.pi : ℂ) := by
    calc Complex.I * (↑Real.pi * (Complex.I * -1))
        = -(Complex.I * Complex.I) * (Real.pi : ℂ) := by ring
      _ = (Real.pi : ℂ) := by simp [Complex.I_mul_I]
  rw [zero_add, hsimp] at h
  exact Complex.ofReal_ne_zero.2 Real.pi_ne_zero h

/-- Hypothesis-sharpness witness in complex dimension `2` (`UnitAddTorus (Fin 4)`): there exist
a complex structure `J` (`J² = -id`) and a smooth `J`-antilinear `(0, 1)`-form that is not
`∂̄`-closed. -/
theorem exists_smooth_antilinear_not_isTorusDelBarClosed_fin4 :
    ∃ (J : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (η : UnitAddTorus (Fin 4) → (Fin 4 → ℝ) → ℂ),
      J.comp J = -LinearMap.id ∧
        IsSmoothTorusOneForm η ∧
          IsTorusAntilinearForm J η ∧
            ¬ IsTorusDelBarClosed J η := by
  let J : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun x ↦ fun
        | 0 => -x 1
        | 1 => x 0
        | 2 => -x 3
        | 3 => x 2
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp [add_comm]
      map_smul' := fun r x ↦ by
        ext i
        fin_cases i <;> simp }
  let n₂ : Fin 4 → ℤ := fun
    | 2 => 1
    | _ => 0
  let η : UnitAddTorus (Fin 4) → (Fin 4 → ℝ) → ℂ :=
    fun x v ↦ mFourier n₂ x * ((v 0 : ℂ) - Complex.I * (v 1 : ℂ))
  refine ⟨J, η, ?_, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    fin_cases i <;> simp [J]
  · intro v
    have h := (TauCeti.UnitAddTorus.smoothFunctions (Fin 4)).smul_mem
      ((v 0 : ℂ) - Complex.I * (v 1 : ℂ))
      (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions n₂)
    have heq : (fun x ↦ η x v) = ((v 0 : ℂ) - Complex.I * (v 1 : ℂ)) • ⇑(mFourier n₂) := by
      ext x
      simp [η, mul_comm]
    rwa [heq]
  · refine IsTorusAntilinearForm.of_add_smul (fun x u v ↦ ?_) (fun x r v ↦ ?_) (fun x v ↦ ?_)
    · simp only [η, Pi.add_apply, Complex.ofReal_add]
      ring
    · simp only [η, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
      ring
    · have hJ0 : J v 0 = -v 1 := rfl
      have hJ1 : J v 1 = v 0 := rfl
      dsimp only [η]
      rw [hJ0, hJ1, Complex.ofReal_neg]
      calc mFourier n₂ x * (-(v 1 : ℂ) - Complex.I * (v 0 : ℂ))
          = mFourier n₂ x * ((Complex.I * Complex.I) * (v 1 : ℂ) - Complex.I * (v 0 : ℂ)) := by
            rw [Complex.I_mul_I]
            ring
        _ = -Complex.I * (mFourier n₂ x * ((v 0 : ℂ) - Complex.I * (v 1 : ℂ))) := by ring
  · intro hclosed
    have h := congrArg (fun g ↦ mFourierCoeff g n₂) (hclosed (Pi.single 2 1) (Pi.single 0 1))
    have hw0 : (fun x ↦ η x (Pi.single 0 1)) = ⇑(mFourier n₂) := by
      ext x
      simp [η]
    have hw2 : (fun x ↦ η x (Pi.single 2 1)) = 0 := by
      ext x
      simp [η]
    rw [hw0, hw2, torusDelBar_zero,
      mFourierCoeff_torusDelBar J (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions n₂)
        (Pi.single 2 1) n₂,
      TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_eq_same, mul_one] at h
    have hrhs : mFourierCoeff (0 : UnitAddTorus (Fin 4) → ℂ) n₂ = 0 := by
      simpa using UnitAddTorus.mFourierCoeff_smul (0 : ℂ)
        (0 : UnitAddTorus (Fin 4) → ℂ) n₂
    rw [hrhs, torusDelBarSymbol] at h
    have hsum1 : ∑ i : Fin 4, (n₂ i : ℂ) * (((Pi.single 2 1 : Fin 4 → ℝ) i : ℝ) : ℂ) = 1 := by
      rw [Finset.sum_eq_single 2 (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (by simp)]
      simp [n₂]
    have hsum2 : ∑ i : Fin 4, (n₂ i : ℂ) * (J (Pi.single 2 1 : Fin 4 → ℝ) i : ℂ) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      fin_cases i <;> simp [n₂, J]
    rw [hsum1, hsum2, mul_zero, add_zero, mul_one] at h
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) h

end Witness

end PaperLib.AlgebraicGeometry

end
