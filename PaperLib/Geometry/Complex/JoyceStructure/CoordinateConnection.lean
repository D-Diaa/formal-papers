/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.JoyceStructure.NuPencil
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Canonical Period Lattices, Coordinate Two-Forms, and the Holomorphic Levi-Civita Connection

Canonical `(2π i)` period-lattice infrastructure, finite-dimensional Fréchet derivative helpers for
endomorphism and bilinear fields, coordinate exterior derivatives and closed two-forms, the
coordinate holomorphic Levi-Civita connection via Koszul's formula, and the Kähler–Nijenhuis
parallelism criterion on complex normed spaces.

## Main definitions

* `PaperLib.JoyceStructure.twoPiILattice`, `joycePeriod`, `stdIntLattice`: canonical `(2π i)`
  period lattices and standard integer periods.
* `PaperLib.JoyceStructure.coordExteriorDeriv`, `IsClosedCoordTwoForm`: coordinate exterior
  derivative and closed holomorphic two-forms.
* `PaperLib.JoyceStructure.IsTorsionFreeCoordConn`, `IsMetricCompatibleCoordConn`, `koszulRHS`,
  `koszulDual`, `leviCivitaGamma`, `covDerivCoord`, `covDerivEndo`, `IsParallelEndo`,
  `nijenhuis`: coordinate holomorphic Levi-Civita connection, covariant derivatives, and Nijenhuis
  tensor.

## Main results

* `PaperLib.JoyceStructure.mem_twoPiILattice_stdIntLattice_iff`,
  `mem_twoPiILattice_stdIntLattice_iff_forall`, `joyceScale_mem_prod_twoPiILattice`,
  `joyceInvolution_mem_prod_twoPiILattice`: characterizations and symmetry invariance of
  `(2π i)` period lattices.
* `PaperLib.JoyceStructure.differentiableAt_endo_apply`, `differentiableAt_bilin_apply`,
  `fderiv_bilin_apply_coordinate_connection`: Fréchet differentiability and product-rule helpers
  for endomorphism and bilinear form fields in finite dimensions.
* `PaperLib.JoyceStructure.isClosedCoordTwoForm_const`, `isClosedCoordTwoForm_add_smul_iff`:
  closedness properties of coordinate two-forms.
* `PaperLib.JoyceStructure.existsUnique_leviCivitaGamma`, `covDerivCoord_torsionFree`,
  `covDerivCoord_metricCompatible`, `nijenhuis_vectorFields`, `nijenhuis_of_eigenfields`,
  `two_mul_covDerivEndo_of_conn`, `isParallelEndo_leviCivita_iff`: existence and uniqueness of
  the holomorphic Levi-Civita connection, Kobayashi–Nomizu identity, and Kähler–Nijenhuis
  parallelism criterion.

## References

* T. Bridgeland, I. A. B. Strachan, *Complex hyperkähler structures defined by Donaldson–Thomas
  invariants*, Lett. Math. Phys. 111 (2021), doi:10.1007/s11005-021-01388-z.
* D. Joyce, *Holomorphic generating functions for invariants counting coherent sheaves on
  Calabi–Yau 3-folds*, Geom. Topol. 11 (2007), 667–725, doi:10.2140/gt.2007.11.667.
* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer-Verlag, Berlin,
  2005, doi:10.1007/b137952, ISBN 978-3-540-21290-4.
* A. L. Besse, *Einstein Manifolds*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3),
  vol. 10, Springer-Verlag, Berlin, 1987, doi:10.1007/978-3-540-74311-8, ISBN 3-540-15279-2.
-/

public section

namespace PaperLib.JoyceStructure

open scoped Topology

/-! ### Canonical `(2π i)` period-lattice API -/

section PeriodLattice

/-- The rescaled period lattice `(2π i) Λ ⊆ E` for a sublattice `Λ : AddSubgroup E`. -/
noncomputable def twoPiILattice {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Λ : AddSubgroup E) : AddSubgroup E :=
  Λ.map ((2 * (Real.pi : ℂ) * Complex.I) • (LinearMap.id : E →ₗ[ℂ] E)).toAddMonoidHom

/-- Defining formula for `twoPiILattice`. -/
theorem twoPiILattice_def {E : Type*} [AddCommGroup E] [Module ℂ E] (Λ : AddSubgroup E) :
    twoPiILattice Λ =
      Λ.map ((2 * (Real.pi : ℂ) * Complex.I) • (LinearMap.id : E →ₗ[ℂ] E)).toAddMonoidHom := by
  rfl

@[grind =] theorem mem_twoPiILattice_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Λ : AddSubgroup E) (v : E) :
    v ∈ twoPiILattice Λ ↔ ∃ γ ∈ Λ, (2 * (Real.pi : ℂ) * Complex.I) • γ = v := by
  exact AddSubgroup.mem_map

/-- Invariance of `twoPiILattice Λ` under negation. -/
theorem neg_mem_twoPiILattice_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Λ : AddSubgroup E) (v : E) : -v ∈ twoPiILattice Λ ↔ v ∈ twoPiILattice Λ :=
  AddSubgroup.neg_mem_iff (twoPiILattice Λ)

/-- Lattice shift `(2 * π * i) • k` in `Fin n → ℂ` for an integer vector `k : Fin n → ℤ`. -/
noncomputable def joycePeriod {n : ℕ} (k : Fin n → ℤ) : Fin n → ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I) • fun r ↦ (k r : ℂ)

/-- Defining formula for `joycePeriod`. -/
theorem joycePeriod_def {n : ℕ} (k : Fin n → ℤ) :
    joycePeriod k = (2 * (Real.pi : ℂ) * Complex.I) • fun r ↦ (k r : ℂ) := by rfl

@[simp, grind =] theorem joycePeriod_apply {n : ℕ} (k : Fin n → ℤ) (r : Fin n) :
    joycePeriod k r = (2 * (Real.pi : ℂ) * Complex.I) * (k r : ℂ) := by rfl

@[simp] theorem joycePeriod_zero {n : ℕ} : joycePeriod (0 : Fin n → ℤ) = 0 := by ext; simp

@[simp] theorem joycePeriod_add {n : ℕ} (k₁ k₂ : Fin n → ℤ) :
    joycePeriod (k₁ + k₂) = joycePeriod k₁ + joycePeriod k₂ := by ext; simp [mul_add]

@[simp] theorem joycePeriod_neg {n : ℕ} (k : Fin n → ℤ) :
    joycePeriod (-k) = -joycePeriod k := by ext; simp

/-- Standard integer lattice `ℤ^n ⊆ Fin n → ℂ`. -/
def stdIntLattice (n : ℕ) : AddSubgroup (Fin n → ℂ) :=
  AddMonoidHom.range
    { toFun := fun k : Fin n → ℤ ↦ fun r ↦ (k r : ℂ)
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp }

/-- Defining formula for `stdIntLattice`. -/
theorem stdIntLattice_def (n : ℕ) :
    stdIntLattice n = AddMonoidHom.range
      { toFun := fun k : Fin n → ℤ ↦ fun r ↦ (k r : ℂ)
        map_zero' := by ext; simp
        map_add' := fun _ _ ↦ by ext; simp } := by rfl

@[grind =] theorem mem_stdIntLattice_iff {n : ℕ} (v : Fin n → ℂ) :
    v ∈ stdIntLattice n ↔ ∃ k : Fin n → ℤ, (fun r ↦ (k r : ℂ)) = v := by rfl

/-- Membership in `twoPiILattice (stdIntLattice n)` via `joycePeriod`. -/
theorem mem_twoPiILattice_stdIntLattice_iff {n : ℕ} (θ : Fin n → ℂ) :
    θ ∈ twoPiILattice (stdIntLattice n) ↔ ∃ k : Fin n → ℤ, θ = joycePeriod k := by
  rw [mem_twoPiILattice_iff]
  exact ⟨fun ⟨γ, hγ, h⟩ ↦ let ⟨k, hk⟩ := (mem_stdIntLattice_iff γ).mp hγ
      ⟨k, by rw [← h, ← hk]; rfl⟩,
    fun ⟨k, hk⟩ ↦ ⟨fun r ↦ (k r : ℂ), (mem_stdIntLattice_iff _).mpr ⟨k, rfl⟩, hk.symm⟩⟩

/-- Coordinatewise characterization of `twoPiILattice (stdIntLattice n)`. -/
theorem mem_twoPiILattice_stdIntLattice_iff_forall {n : ℕ} (θ : Fin n → ℂ) :
    θ ∈ twoPiILattice (stdIntLattice n) ↔
      ∀ i : Fin n, ∃ k : ℤ, θ i = (k : ℂ) * (2 * Real.pi * Complex.I) := by
  rw [mem_twoPiILattice_stdIntLattice_iff]
  refine ⟨fun ⟨k, hk⟩ i ↦ ⟨k i, by rw [hk, joycePeriod_apply, mul_comm]⟩, fun h ↦ ?_⟩
  choose k hk using h; exact ⟨k, funext fun i ↦ by rw [hk i, joycePeriod_apply, mul_comm]⟩

@[grind =] theorem mem_prod_bot_twoPiILattice_iff {n : ℕ}
    (Λ : AddSubgroup (Fin n → ℂ)) (x : (Fin n → ℂ) × (Fin n → ℂ)) :
    x ∈ AddSubgroup.prod (⊥ : AddSubgroup (Fin n → ℂ)) (twoPiILattice Λ) ↔
      x.1 = 0 ∧ x.2 ∈ twoPiILattice Λ := by simp [AddSubgroup.mem_prod]

/-- The `ℂ*`-scaling action `joyceScale t` preserves `⊥ × twoPiILattice Λ`. -/
theorem joyceScale_mem_prod_twoPiILattice {n : ℕ} (Λ : AddSubgroup (Fin n → ℂ)) (t : ℂ)
    {x : (Fin n → ℂ) × (Fin n → ℂ)}
    (hx : x ∈ AddSubgroup.prod (⊥ : AddSubgroup (Fin n → ℂ)) (twoPiILattice Λ)) :
    joyceScale t x ∈ AddSubgroup.prod (⊥ : AddSubgroup (Fin n → ℂ)) (twoPiILattice Λ) := by
  rw [mem_prod_bot_twoPiILattice_iff] at hx ⊢
  rw [joyceScale_def]
  exact ⟨by simp [hx.1], hx.2⟩

/-- The fiber involution `joyceInvolution` preserves `⊥ × twoPiILattice Λ`. -/
theorem joyceInvolution_mem_prod_twoPiILattice {n : ℕ} (Λ : AddSubgroup (Fin n → ℂ))
    {x : (Fin n → ℂ) × (Fin n → ℂ)}
    (hx : x ∈ AddSubgroup.prod (⊥ : AddSubgroup (Fin n → ℂ)) (twoPiILattice Λ)) :
    joyceInvolution x ∈ AddSubgroup.prod (⊥ : AddSubgroup (Fin n → ℂ)) (twoPiILattice Λ) := by
  rw [mem_prod_bot_twoPiILattice_iff] at hx ⊢
  rw [joyceInvolution_def]
  exact ⟨hx.1, (twoPiILattice Λ).neg_mem hx.2⟩

end PeriodLattice

/-! ### Finite-dimensional calculus helpers for endomorphism and bilinear fields -/

section CalculusHelpers

private lemma sum_linear {ι M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (f : M → N) (hf0 : f 0 = 0) (hfa : ∀ a b, f (a + b) = f a + f b)
    (s : Finset ι) (g : ι → M) : f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf0]
  | @insert i s hi ih => rw [Finset.sum_insert hi, hfa, ih, Finset.sum_insert hi]

section LinearFDeriv
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

private lemma fderiv_bilin_add_left {g : V → LinearMap.BilinForm ℂ W} {x : V}
    (hg : ∀ a b : W, DifferentiableAt ℂ (fun y ↦ g y a b) x) (u : V) (v₁ v₂ w : W) :
    fderiv ℂ (fun y ↦ g y (v₁ + v₂) w) x u =
      fderiv ℂ (fun y ↦ g y v₁ w) x u + fderiv ℂ (fun y ↦ g y v₂ w) x u := by
  rw [show (fun y ↦ g y (v₁ + v₂) w) = fun y ↦ g y v₁ w + g y v₂ w from
    funext fun y ↦ (g y).add_left v₁ v₂ w, fderiv_fun_add (hg v₁ w) (hg v₂ w), add_apply]

private lemma fderiv_bilin_smul_left {g : V → LinearMap.BilinForm ℂ W} {x : V}
    (hg : ∀ a b : W, DifferentiableAt ℂ (fun y ↦ g y a b) x) (c : ℂ) (u : V) (v w : W) :
    fderiv ℂ (fun y ↦ g y (c • v) w) x u = c * fderiv ℂ (fun y ↦ g y v w) x u := by
  rw [show (fun y ↦ g y (c • v) w) = fun y ↦ c * g y v w from funext fun y ↦ by simp,
    ((hg v w).hasFDerivAt.const_mul c).fderiv, smul_apply, smul_eq_mul]

private lemma fderiv_bilin_add_right {g : V → LinearMap.BilinForm ℂ W} {x : V}
    (hg : ∀ a b : W, DifferentiableAt ℂ (fun y ↦ g y a b) x) (u : V) (v w₁ w₂ : W) :
    fderiv ℂ (fun y ↦ g y v (w₁ + w₂)) x u =
      fderiv ℂ (fun y ↦ g y v w₁) x u + fderiv ℂ (fun y ↦ g y v w₂) x u := by
  rw [show (fun y ↦ g y v (w₁ + w₂)) = fun y ↦ g y v w₁ + g y v w₂ from
    funext fun y ↦ (g y).add_right v w₁ w₂, fderiv_fun_add (hg v w₁) (hg v w₂), add_apply]

private lemma fderiv_bilin_smul_right {g : V → LinearMap.BilinForm ℂ W} {x : V}
    (hg : ∀ a b : W, DifferentiableAt ℂ (fun y ↦ g y a b) x) (c : ℂ) (u : V) (v w : W) :
    fderiv ℂ (fun y ↦ g y v (c • w)) x u = c * fderiv ℂ (fun y ↦ g y v w) x u := by
  rw [show (fun y ↦ g y v (c • w)) = fun y ↦ c * g y v w from funext fun y ↦ by simp,
    ((hg v w).hasFDerivAt.const_mul c).fderiv, smul_apply, smul_eq_mul]

private lemma fderiv_endo_add {T : V → Module.End ℂ W} {x : V}
    (hT : ∀ v : W, DifferentiableAt ℂ (fun y ↦ T y v) x) (u : V) (v₁ v₂ : W) :
    fderiv ℂ (fun y ↦ T y (v₁ + v₂)) x u =
      fderiv ℂ (fun y ↦ T y v₁) x u + fderiv ℂ (fun y ↦ T y v₂) x u := by
  rw [show (fun y ↦ T y (v₁ + v₂)) = fun y ↦ T y v₁ + T y v₂ from
    funext fun y ↦ (T y).map_add v₁ v₂, fderiv_fun_add (hT v₁) (hT v₂), add_apply]

private lemma fderiv_endo_smul {T : V → Module.End ℂ W} {x : V}
    (hT : ∀ v : W, DifferentiableAt ℂ (fun y ↦ T y v) x) (c : ℂ) (u : V) (v : W) :
    fderiv ℂ (fun y ↦ T y (c • v)) x u = c • fderiv ℂ (fun y ↦ T y v) x u := by
  rw [show (fun y ↦ T y (c • v)) = c • fun y ↦ T y v from funext fun y ↦ (T y).map_smul c v,
    ((hT v).hasFDerivAt.const_smul c).fderiv, smul_apply]
end LinearFDeriv

section FiniteDim
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

private lemma endo_eq_basis_sum (b : Module.Basis (Fin (Module.finrank ℂ W)) ℂ W)
    (T : Module.End ℂ W) (w : W) : T w = ∑ i, (b.coord i).toContinuousLinearMap w • T (b i) := by
  have hc : ∀ i, (b.coord i).toContinuousLinearMap w = b.repr w i := fun _ ↦ rfl
  conv_lhs => rw [← b.sum_repr w]; simp only [map_sum, map_smul, ← hc]

/-- Fréchet differentiability of applying an endomorphism field `T` to a differentiable field `X`.
-/
theorem differentiableAt_endo_apply {T : V → Module.End ℂ W} {X : V → W} {x : V}
    (hT : ∀ v : W, DifferentiableAt ℂ (fun y ↦ T y v) x) (hX : DifferentiableAt ℂ X x) :
    DifferentiableAt ℂ (fun y ↦ T y (X y)) x := by
  let b := Module.finBasis ℂ W
  rw [show (fun y ↦ T y (X y)) = fun y ↦ ∑ i, (b.coord i).toContinuousLinearMap (X y) • T y (b i)
    from funext fun y ↦ endo_eq_basis_sum b (T y) (X y)]
  exact DifferentiableAt.fun_sum fun i _ ↦
    ((b.coord i).toContinuousLinearMap.differentiableAt.comp x hX).smul (hT (b i))

private lemma fderiv_endo_apply {T : V → Module.End ℂ W} {X : V → W} {x : V}
    (hT : ∀ v : W, DifferentiableAt ℂ (fun y ↦ T y v) x) (hX : DifferentiableAt ℂ X x) (u : V) :
    fderiv ℂ (fun y ↦ T y (X y)) x u = fderiv ℂ (fun y ↦ T y (X x)) x u + T x (fderiv ℂ X x u) := by
  let b := Module.finBasis ℂ W
  have hfd := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    ((b.coord i).toContinuousLinearMap.hasFDerivAt.comp x hX.hasFDerivAt).smul
      (hT (b i)).hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ endo_eq_basis_sum b (T y) (X y))
  have hfd0 := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hT (b i)).hasFDerivAt.const_smul
    ((b.coord i).toContinuousLinearMap (X x))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ endo_eq_basis_sum b (T y) (X x))
  rw [hfd.fderiv, hfd0.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, Finset.sum_add_distrib]
  congr 1; exact (endo_eq_basis_sum b (T x) (fderiv ℂ X x u)).symm

private lemma bilin_eq_basis_sum (b : Module.Basis (Fin (Module.finrank ℂ W)) ℂ W)
    (B : LinearMap.BilinForm ℂ W) (w₁ w₂ : W) : B w₁ w₂ = ∑ i, ∑ j,
      (b.coord i).toContinuousLinearMap w₁ * (b.coord j).toContinuousLinearMap w₂ * B (b i) (b j) :=
  by
  have heq : ∀ w, w = ∑ i, (b.coord i).toContinuousLinearMap w • b i := fun w ↦ (b.sum_repr w).symm
  conv_lhs => rw [heq w₁, heq w₂]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Fréchet differentiability of pairing a bilinear form field `g` with differentiable vector fields
`Y` and `Z`. -/
theorem differentiableAt_bilin_apply {g : V → LinearMap.BilinForm ℂ W} {Y Z : V → W} {x : V}
    (hg : ∀ a b : W, DifferentiableAt ℂ (fun y ↦ g y a b) x)
    (hY : DifferentiableAt ℂ Y x) (hZ : DifferentiableAt ℂ Z x) :
    DifferentiableAt ℂ (fun y ↦ g y (Y y) (Z y)) x := by
  let b := Module.finBasis ℂ W
  rw [show (fun y ↦ g y (Y y) (Z y)) = fun y ↦ ∑ i, ∑ j, (b.coord i).toContinuousLinearMap (Y y) *
      (b.coord j).toContinuousLinearMap (Z y) * g y (b i) (b j) from
    funext fun y ↦ bilin_eq_basis_sum b (g y) (Y y) (Z y)]
  exact DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
    (((b.coord i).toContinuousLinearMap.differentiableAt.comp x hY).mul
      ((b.coord j).toContinuousLinearMap.differentiableAt.comp x hZ)).mul (hg (b i) (b j))

/-- Product-rule formula for the Fréchet derivative of `y ↦ g y (Y y) (Z y)` in finite dimensions.
-/
theorem fderiv_bilin_apply_coordinate_connection {g : V → LinearMap.BilinForm ℂ W}
    {Y Z : V → W} {x : V}
    (hg : ∀ a b : W, DifferentiableAt ℂ (fun y ↦ g y a b) x)
    (hY : DifferentiableAt ℂ Y x) (hZ : DifferentiableAt ℂ Z x) (u : V) :
    fderiv ℂ (fun y ↦ g y (Y y) (Z y)) x u = fderiv ℂ (fun y ↦ g y (Y x) (Z x)) x u +
      g x (fderiv ℂ Y x u) (Z x) + g x (Y x) (fderiv ℂ Z x u) := by
  let b := Module.finBasis ℂ W
  have hfd := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (((b.coord i).toContinuousLinearMap.hasFDerivAt.comp x hY.hasFDerivAt).mul
        ((b.coord j).toContinuousLinearMap.hasFDerivAt.comp x hZ.hasFDerivAt)).mul
          (hg (b i) (b j)).hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ bilin_eq_basis_sum b (g y) (Y y) (Z y))
  have hfd0 := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      ((hg (b i) (b j)).hasFDerivAt.const_mul ((b.coord i).toContinuousLinearMap (Y x) *
        (b.coord j).toContinuousLinearMap (Z x)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ bilin_eq_basis_sum b (g y) (Y x) (Z x))
  rw [hfd.fderiv, hfd0.fderiv, bilin_eq_basis_sum b (g x) (fderiv ℂ Y x u) (Z x),
    bilin_eq_basis_sum b (g x) (Y x) (fderiv ℂ Z x u)]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, Function.comp_apply,
    ContinuousLinearMap.comp_apply, Pi.mul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
end FiniteDim

end CalculusHelpers

/-! ### Coordinate exterior derivative and closed two-forms -/

section CoordTwoForm
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Coordinate exterior derivative `(dΩ)_x(u, v, w) = ∂_u(Ω(v, w)) + ∂_v(Ω(w, u)) + ∂_w(Ω(u, v))`.
-/
noncomputable def coordExteriorDeriv (Ω : V → LinearMap.BilinForm ℂ V) (x u v w : V) : ℂ :=
  fderiv ℂ (fun y ↦ Ω y v w) x u + fderiv ℂ (fun y ↦ Ω y w u) x v + fderiv ℂ (fun y ↦ Ω y u v) x w

/-- Defining formula for `coordExteriorDeriv`. -/
theorem coordExteriorDeriv_def (Ω : V → LinearMap.BilinForm ℂ V) (x u v w : V) :
    coordExteriorDeriv Ω x u v w = fderiv ℂ (fun y ↦ Ω y v w) x u +
      fderiv ℂ (fun y ↦ Ω y w u) x v + fderiv ℂ (fun y ↦ Ω y u v) x w := by rfl

@[simp, grind =] theorem coordExteriorDeriv_apply (Ω : V → LinearMap.BilinForm ℂ V)
    (x u v w : V) : coordExteriorDeriv Ω x u v w = fderiv ℂ (fun y ↦ Ω y v w) x u +
      fderiv ℂ (fun y ↦ Ω y w u) x v + fderiv ℂ (fun y ↦ Ω y u v) x w := by rfl

/-- Constant two-forms have vanishing coordinate exterior derivative. -/
theorem coordExteriorDeriv_const (Ω₀ : LinearMap.BilinForm ℂ V) (x u v w : V) :
    coordExteriorDeriv (fun _ ↦ Ω₀) x u v w = 0 := by simp

/-- Cyclic invariance `dΩ(u, v, w) = dΩ(v, w, u)`. -/
theorem coordExteriorDeriv_cycle (Ω : V → LinearMap.BilinForm ℂ V) (x u v w : V) :
    coordExteriorDeriv Ω x u v w = coordExteriorDeriv Ω x v w u := by
  simp only [coordExteriorDeriv_apply]; ring

/-- Linearity of `coordExteriorDeriv` in the field `Ω` under addition. -/
theorem coordExteriorDeriv_add {Ω₁ Ω₂ : V → LinearMap.BilinForm ℂ V} {x : V}
    (h₁ : ∀ a b : V, DifferentiableAt ℂ (fun y ↦ Ω₁ y a b) x)
    (h₂ : ∀ a b : V, DifferentiableAt ℂ (fun y ↦ Ω₂ y a b) x) (u v w : V) :
    coordExteriorDeriv (fun y ↦ Ω₁ y + Ω₂ y) x u v w =
      coordExteriorDeriv Ω₁ x u v w + coordExteriorDeriv Ω₂ x u v w := by
  simp only [coordExteriorDeriv_apply, LinearMap.add_apply]
  rw [fderiv_fun_add (h₁ v w) (h₂ v w), fderiv_fun_add (h₁ w u) (h₂ w u),
    fderiv_fun_add (h₁ u v) (h₂ u v)]; simp only [add_apply]; ring

/-- Linearity of `coordExteriorDeriv` in the field `Ω` under scalar multiplication. -/
theorem coordExteriorDeriv_smul {Ω : V → LinearMap.BilinForm ℂ V} {x : V}
    (hΩ : ∀ a b : V, DifferentiableAt ℂ (fun y ↦ Ω y a b) x) (c : ℂ) (u v w : V) :
    coordExteriorDeriv (fun y ↦ c • Ω y) x u v w = c * coordExteriorDeriv Ω x u v w := by
  have hsm : ∀ a b, (fun y ↦ (c • Ω y) a b) = fun y ↦ c * Ω y a b := fun _ _ ↦ rfl
  simp only [coordExteriorDeriv_apply]
  rw [hsm v w, hsm w u, hsm u v, ((hΩ v w).hasFDerivAt.const_mul c).fderiv,
    ((hΩ w u).hasFDerivAt.const_mul c).fderiv, ((hΩ u v).hasFDerivAt.const_mul c).fderiv]
  simp only [smul_apply, smul_eq_mul]; ring

/-- Additivity of `coordExteriorDeriv` in the first tangent argument. -/
theorem coordExteriorDeriv_add_fst {Ω : V → LinearMap.BilinForm ℂ V} {x : V}
    (hΩ : ∀ a b : V, DifferentiableAt ℂ (fun y ↦ Ω y a b) x) (u₁ u₂ v w : V) :
    coordExteriorDeriv Ω x (u₁ + u₂) v w =
      coordExteriorDeriv Ω x u₁ v w + coordExteriorDeriv Ω x u₂ v w := by
  simp only [coordExteriorDeriv_apply]
  rw [(fderiv ℂ (fun y ↦ Ω y v w) x).map_add, fderiv_bilin_add_right hΩ,
    fderiv_bilin_add_left hΩ]; ring

/-- Scalar homogeneity of `coordExteriorDeriv` in the first tangent argument. -/
theorem coordExteriorDeriv_smul_fst {Ω : V → LinearMap.BilinForm ℂ V} {x : V}
    (hΩ : ∀ a b : V, DifferentiableAt ℂ (fun y ↦ Ω y a b) x) (c : ℂ) (u v w : V) :
    coordExteriorDeriv Ω x (c • u) v w = c * coordExteriorDeriv Ω x u v w := by
  simp only [coordExteriorDeriv_apply]
  rw [(fderiv ℂ (fun y ↦ Ω y v w) x).map_smul, smul_eq_mul, fderiv_bilin_smul_right hΩ,
    fderiv_bilin_smul_left hΩ]; ring

/-- Additivity of `coordExteriorDeriv` in the second tangent argument. -/
theorem coordExteriorDeriv_add_snd {Ω : V → LinearMap.BilinForm ℂ V} {x : V}
    (hΩ : ∀ a b : V, DifferentiableAt ℂ (fun y ↦ Ω y a b) x) (u v₁ v₂ w : V) :
    coordExteriorDeriv Ω x u (v₁ + v₂) w =
      coordExteriorDeriv Ω x u v₁ w + coordExteriorDeriv Ω x u v₂ w := by
  rw [coordExteriorDeriv_cycle, coordExteriorDeriv_add_fst hΩ,
    ← coordExteriorDeriv_cycle Ω x u v₁ w, ← coordExteriorDeriv_cycle Ω x u v₂ w]

/-- Scalar homogeneity of `coordExteriorDeriv` in the second tangent argument. -/
theorem coordExteriorDeriv_smul_snd {Ω : V → LinearMap.BilinForm ℂ V} {x : V}
    (hΩ : ∀ a b : V, DifferentiableAt ℂ (fun y ↦ Ω y a b) x) (c : ℂ) (u v w : V) :
    coordExteriorDeriv Ω x u (c • v) w = c * coordExteriorDeriv Ω x u v w := by
  rw [coordExteriorDeriv_cycle, coordExteriorDeriv_smul_fst hΩ, ← coordExteriorDeriv_cycle]

/-- Additivity of `coordExteriorDeriv` in the third tangent argument. -/
theorem coordExteriorDeriv_add_thd {Ω : V → LinearMap.BilinForm ℂ V} {x : V}
    (hΩ : ∀ a b : V, DifferentiableAt ℂ (fun y ↦ Ω y a b) x) (u v w₁ w₂ : V) :
    coordExteriorDeriv Ω x u v (w₁ + w₂) =
      coordExteriorDeriv Ω x u v w₁ + coordExteriorDeriv Ω x u v w₂ := by
  rw [coordExteriorDeriv_cycle, coordExteriorDeriv_cycle Ω x v, coordExteriorDeriv_add_fst hΩ,
    ← coordExteriorDeriv_cycle Ω x v w₁ u, ← coordExteriorDeriv_cycle Ω x u v w₁,
    ← coordExteriorDeriv_cycle Ω x v w₂ u, ← coordExteriorDeriv_cycle Ω x u v w₂]

/-- Scalar homogeneity of `coordExteriorDeriv` in the third tangent argument. -/
theorem coordExteriorDeriv_smul_thd {Ω : V → LinearMap.BilinForm ℂ V} {x : V}
    (hΩ : ∀ a b : V, DifferentiableAt ℂ (fun y ↦ Ω y a b) x) (c : ℂ) (u v w : V) :
    coordExteriorDeriv Ω x u v (c • w) = c * coordExteriorDeriv Ω x u v w := by
  rw [coordExteriorDeriv_cycle, coordExteriorDeriv_cycle Ω x v, coordExteriorDeriv_smul_fst hΩ,
    ← coordExteriorDeriv_cycle Ω x v, ← coordExteriorDeriv_cycle]

/-- Antisymmetry of `coordExteriorDeriv` under swapping the first two arguments. -/
theorem coordExteriorDeriv_swap_fst_snd {Ω : V → LinearMap.BilinForm ℂ V} {U : Set V}
    (hU : IsOpen U) (hAlt : ∀ y ∈ U, (Ω y).IsAlt) {x : V} (hx : x ∈ U) (u v w : V) :
    coordExteriorDeriv Ω x u v w = -coordExteriorDeriv Ω x v u w := by
  have hSkew : ∀ a b, (fun y ↦ Ω y a b) =ᶠ[𝓝 x] fun y ↦ -Ω y b a := fun a b ↦ by
    filter_upwards [hU.mem_nhds hx] with y hy; exact ((hAlt y hy).neg_eq b a).symm
  simp only [coordExteriorDeriv_apply]
  rw [(hSkew v w).fderiv_eq, (hSkew w u).fderiv_eq, (hSkew u v).fderiv_eq,
    fderiv_fun_neg, fderiv_fun_neg, fderiv_fun_neg]; simp only [neg_apply]; ring

/-- Antisymmetry of `coordExteriorDeriv` under swapping the last two arguments. -/
theorem coordExteriorDeriv_swap_snd_thd {Ω : V → LinearMap.BilinForm ℂ V} {U : Set V}
    (hU : IsOpen U) (hAlt : ∀ y ∈ U, (Ω y).IsAlt) {x : V} (hx : x ∈ U) (u v w : V) :
    coordExteriorDeriv Ω x u v w = -coordExteriorDeriv Ω x u w v := by
  rw [coordExteriorDeriv_cycle, coordExteriorDeriv_swap_fst_snd hU hAlt hx,
    coordExteriorDeriv_cycle, coordExteriorDeriv_cycle]

/-- Closedness of a field of holomorphic bilinear two-forms `Ω` on `U`. -/
def IsClosedCoordTwoForm (Ω : V → LinearMap.BilinForm ℂ V) (U : Set V) : Prop :=
  ∀ x ∈ U, (Ω x).IsAlt ∧ (∀ u v : V, DifferentiableAt ℂ (fun y ↦ Ω y u v) x) ∧
    ∀ u v w : V, coordExteriorDeriv Ω x u v w = 0

/-- Defining equivalence for `IsClosedCoordTwoForm`. -/
theorem isClosedCoordTwoForm_iff (Ω : V → LinearMap.BilinForm ℂ V) (U : Set V) :
    IsClosedCoordTwoForm Ω U ↔ ∀ x ∈ U, (Ω x).IsAlt ∧
      (∀ u v : V, DifferentiableAt ℂ (fun y ↦ Ω y u v) x) ∧
      ∀ u v w : V, coordExteriorDeriv Ω x u v w = 0 := by rfl

/-- Every constant alternating bilinear form is closed on any set `U`. -/
theorem isClosedCoordTwoForm_const {Ω₀ : LinearMap.BilinForm ℂ V} (hAlt : Ω₀.IsAlt) (U : Set V) :
    IsClosedCoordTwoForm (fun _ ↦ Ω₀) U := fun _ _ ↦
  ⟨hAlt, fun _ _ ↦ differentiableAt_const _, fun _ _ _ ↦ coordExteriorDeriv_const Ω₀ _ _ _ _⟩

/-- Closure of `IsClosedCoordTwoForm` under addition. -/
theorem IsClosedCoordTwoForm.add {Ω₁ Ω₂ : V → LinearMap.BilinForm ℂ V} {U : Set V}
    (h₁ : IsClosedCoordTwoForm Ω₁ U) (h₂ : IsClosedCoordTwoForm Ω₂ U) :
    IsClosedCoordTwoForm (fun y ↦ Ω₁ y + Ω₂ y) U := fun x hx ↦
  ⟨(h₁ x hx).1.add (h₂ x hx).1, fun u v ↦ ((h₁ x hx).2.1 u v).add ((h₂ x hx).2.1 u v),
    fun u v w ↦ by rw [coordExteriorDeriv_add (h₁ x hx).2.1 (h₂ x hx).2.1,
      (h₁ x hx).2.2 u v w, (h₂ x hx).2.2 u v w, add_zero]⟩

/-- Closure of `IsClosedCoordTwoForm` under scalar multiplication. -/
theorem IsClosedCoordTwoForm.smul {Ω : V → LinearMap.BilinForm ℂ V} {U : Set V}
    (hΩ : IsClosedCoordTwoForm Ω U) (c : ℂ) :
    IsClosedCoordTwoForm (fun y ↦ c • Ω y) U := fun x hx ↦
  ⟨(hΩ x hx).1.smul c, fun u v ↦ ((hΩ x hx).2.1 u v).const_smul c, fun u v w ↦ by
    rw [coordExteriorDeriv_smul (hΩ x hx).2.1, (hΩ x hx).2.2 u v w, mul_zero]⟩

/-- Subtracting a closed two-form preserves/reflects closedness when `c ≠ 0`. -/
theorem isClosedCoordTwoForm_add_smul_iff {Ω₀ Ω₁ : V → LinearMap.BilinForm ℂ V} {U : Set V}
    (h₀ : IsClosedCoordTwoForm Ω₀ U) {c : ℂ} (hc : c ≠ 0) :
    IsClosedCoordTwoForm (fun y ↦ Ω₀ y + c • Ω₁ y) U ↔ IsClosedCoordTwoForm Ω₁ U := by
  refine ⟨fun hsum ↦ ?_, fun h₁ ↦ h₀.add (h₁.smul c)⟩
  have heq : (fun y ↦ c⁻¹ • ((Ω₀ y + c • Ω₁ y) + (-1 : ℂ) • Ω₀ y)) = Ω₁ := by
    funext y; ext u v; simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    field_simp [hc]; ring
  rw [← heq]; exact (hsum.add (h₀.smul (-1))).smul c⁻¹

end CoordTwoForm

/-! ### Coordinate holomorphic Levi-Civita connection and Kähler–Nijenhuis criterion -/

section LeviCivitaAndKahler

section ConnDefs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Torsion-freeness of a coordinate Christoffel connection `Γ` on `U`: `Γ x u v = Γ x v u`. -/
def IsTorsionFreeCoordConn (Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V) (U : Set V) : Prop :=
  ∀ x ∈ U, ∀ u v : V, Γ x u v = Γ x v u

/-- Defining equivalence for `IsTorsionFreeCoordConn`. -/
theorem isTorsionFreeCoordConn_iff (Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V) (U : Set V) :
    IsTorsionFreeCoordConn Γ U ↔ ∀ x ∈ U, ∀ u v : V, Γ x u v = Γ x v u := by rfl

/-- Metric compatibility of `Γ` with `g` on `U`: `∂_u(g(v, w)) = g(Γ(u, v), w) + g(v, Γ(u, w))`. -/
def IsMetricCompatibleCoordConn (g : V → LinearMap.BilinForm ℂ V)
    (Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V) (U : Set V) : Prop :=
  ∀ x ∈ U, (∀ v w : V, DifferentiableAt ℂ (fun y ↦ g y v w) x) ∧
    ∀ u v w : V, fderiv ℂ (fun y ↦ g y v w) x u = g x (Γ x u v) w + g x v (Γ x u w)

/-- Defining equivalence for `IsMetricCompatibleCoordConn`. -/
theorem isMetricCompatibleCoordConn_iff (g : V → LinearMap.BilinForm ℂ V)
    (Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V) (U : Set V) :
    IsMetricCompatibleCoordConn g Γ U ↔
      ∀ x ∈ U, (∀ v w : V, DifferentiableAt ℂ (fun y ↦ g y v w) x) ∧
        ∀ u v w : V, fderiv ℂ (fun y ↦ g y v w) x u = g x (Γ x u v) w + g x v (Γ x u w) := by
  rfl

/-- Koszul right-hand side `(1/2) * (∂_u g(v, w) + ∂_v g(u, w) - ∂_w g(u, v))`. -/
noncomputable def koszulRHS (g : V → LinearMap.BilinForm ℂ V) (x u v w : V) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℂ (fun y ↦ g y v w) x u +
    fderiv ℂ (fun y ↦ g y u w) x v - fderiv ℂ (fun y ↦ g y u v) x w)

/-- Defining formula for `koszulRHS`. -/
theorem koszulRHS_def (g : V → LinearMap.BilinForm ℂ V) (x u v w : V) :
    koszulRHS g x u v w = (2 : ℂ)⁻¹ * (fderiv ℂ (fun y ↦ g y v w) x u +
      fderiv ℂ (fun y ↦ g y u w) x v - fderiv ℂ (fun y ↦ g y u v) x w) := by rfl

@[simp, grind =] theorem koszulRHS_apply (g : V → LinearMap.BilinForm ℂ V) (x u v w : V) :
    koszulRHS g x u v w = (2 : ℂ)⁻¹ * (fderiv ℂ (fun y ↦ g y v w) x u +
      fderiv ℂ (fun y ↦ g y u w) x v - fderiv ℂ (fun y ↦ g y u v) x w) := by rfl

/-- Any torsion-free, metric-compatible connection satisfies Koszul's identity. -/
theorem apply_conn_eq_koszulRHS {g : V → LinearMap.BilinForm ℂ V}
    {Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V} {U : Set V} (hSymm : ∀ x ∈ U, (g x).IsSymm)
    (hTF : IsTorsionFreeCoordConn Γ U) (hMC : IsMetricCompatibleCoordConn g Γ U)
    {x : V} (hx : x ∈ U) (u v w : V) :
    g x (Γ x u v) w = koszulRHS g x u v w := by
  have h1 := (hMC x hx).2 u v w
  have h2 := (hMC x hx).2 v u w
  have h3 := (hMC x hx).2 w u v
  rw [hTF x hx v u, (hSymm x hx).eq u (Γ x v w)] at h2
  rw [hTF x hx w u, hTF x hx w v, (hSymm x hx).eq u (Γ x v w)] at h3
  rw [koszulRHS_apply, h1, h2, h3, (hSymm x hx).eq (Γ x u w) v]
  have h2c : (2 : ℂ) ≠ 0 := two_ne_zero; field_simp [h2c]; ring

private lemma koszulRHS_add_fst {g : V → LinearMap.BilinForm ℂ V} {x : V}
    (hg : ∀ a b : V, DifferentiableAt ℂ (fun y ↦ g y a b) x) (u₁ u₂ v w : V) :
    koszulRHS g x (u₁ + u₂) v w = koszulRHS g x u₁ v w + koszulRHS g x u₂ v w := by
  simp only [koszulRHS_apply]
  rw [map_add, fderiv_bilin_add_left hg, fderiv_bilin_add_left hg]; ring

private lemma koszulRHS_smul_fst {g : V → LinearMap.BilinForm ℂ V} {x : V}
    (hg : ∀ a b : V, DifferentiableAt ℂ (fun y ↦ g y a b) x) (c : ℂ) (u v w : V) :
    koszulRHS g x (c • u) v w = c * koszulRHS g x u v w := by
  simp only [koszulRHS_apply]
  rw [map_smul, smul_eq_mul, fderiv_bilin_smul_left hg, fderiv_bilin_smul_left hg]; ring

private lemma koszulRHS_add_snd {g : V → LinearMap.BilinForm ℂ V} {x : V}
    (hg : ∀ a b : V, DifferentiableAt ℂ (fun y ↦ g y a b) x) (u v₁ v₂ w : V) :
    koszulRHS g x u (v₁ + v₂) w = koszulRHS g x u v₁ w + koszulRHS g x u v₂ w := by
  simp only [koszulRHS_apply]
  rw [fderiv_bilin_add_left hg, map_add, fderiv_bilin_add_right hg]; ring

private lemma koszulRHS_smul_snd {g : V → LinearMap.BilinForm ℂ V} {x : V}
    (hg : ∀ a b : V, DifferentiableAt ℂ (fun y ↦ g y a b) x) (c : ℂ) (u v w : V) :
    koszulRHS g x u (c • v) w = c * koszulRHS g x u v w := by
  simp only [koszulRHS_apply]
  rw [fderiv_bilin_smul_left hg, map_smul, smul_eq_mul, fderiv_bilin_smul_right hg]; ring

private lemma koszulRHS_add_thd {g : V → LinearMap.BilinForm ℂ V} {x : V}
    (hg : ∀ a b : V, DifferentiableAt ℂ (fun y ↦ g y a b) x) (u v w₁ w₂ : V) :
    koszulRHS g x u v (w₁ + w₂) = koszulRHS g x u v w₁ + koszulRHS g x u v w₂ := by
  simp only [koszulRHS_apply]; rw [fderiv_bilin_add_right hg, fderiv_bilin_add_right hg, map_add]
  ring

private lemma koszulRHS_smul_thd {g : V → LinearMap.BilinForm ℂ V} {x : V}
    (hg : ∀ a b : V, DifferentiableAt ℂ (fun y ↦ g y a b) x) (c : ℂ) (u v w : V) :
    koszulRHS g x u v (c • w) = c * koszulRHS g x u v w := by
  simp only [koszulRHS_apply]
  rw [fderiv_bilin_smul_right hg, fderiv_bilin_smul_right hg, map_smul, smul_eq_mul]; ring

/-- Coordinate covariant derivative `∇_X Y(x) = DY(x)(X x) + Γ x (X x) (Y x)`. -/
noncomputable def covDerivCoord (Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V) (X Y : V → V) (x : V) : V :=
  fderiv ℂ Y x (X x) + Γ x (X x) (Y x)

/-- Defining formula for `covDerivCoord`. -/
theorem covDerivCoord_def (Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V) (X Y : V → V) (x : V) :
    covDerivCoord Γ X Y x = fderiv ℂ Y x (X x) + Γ x (X x) (Y x) := by rfl

@[simp, grind =] theorem covDerivCoord_apply (Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V) (X Y : V → V) (x : V) :
    covDerivCoord Γ X Y x = fderiv ℂ Y x (X x) + Γ x (X x) (Y x) := by rfl

/-- A torsion-free connection satisfies `∇_X Y - ∇_Y X = [X, Y]`. -/
theorem covDerivCoord_torsionFree {Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V} {U : Set V}
    (hTF : IsTorsionFreeCoordConn Γ U) {x : V} (hx : x ∈ U) (X Y : V → V) :
    covDerivCoord Γ X Y x - covDerivCoord Γ Y X x = VectorField.lieBracket ℂ X Y x := by
  change (fderiv ℂ Y x (X x) + Γ x (X x) (Y x)) - (fderiv ℂ X x (Y x) + Γ x (Y x) (X x)) =
    fderiv ℂ Y x (X x) - fderiv ℂ X x (Y x)
  rw [hTF x hx (X x) (Y x)]; abel

/-- Covariant derivative of an endomorphism field:
`(∇_u T)(v) = ∂_u(T v) + Γ(u, T v) - T(Γ(u, v))`. -/
noncomputable def covDerivEndo (Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V) (T : V → Module.End ℂ V)
    (x u v : V) : V :=
  fderiv ℂ (fun y ↦ T y v) x u + Γ x u (T x v) - T x (Γ x u v)

/-- Defining formula for `covDerivEndo`. -/
theorem covDerivEndo_def (Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V) (T : V → Module.End ℂ V) (x u v : V) :
    covDerivEndo Γ T x u v = fderiv ℂ (fun y ↦ T y v) x u + Γ x u (T x v) - T x (Γ x u v) := by rfl

@[simp, grind =] theorem covDerivEndo_apply (Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V) (T : V → Module.End ℂ V)
    (x u v : V) :
    covDerivEndo Γ T x u v = fderiv ℂ (fun y ↦ T y v) x u + Γ x u (T x v) - T x (Γ x u v) := by rfl

/-- Parallelism of an endomorphism field `T` with respect to `Γ` on `U`. -/
def IsParallelEndo (Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V) (T : V → Module.End ℂ V) (U : Set V) : Prop :=
  ∀ x ∈ U, (∀ v : V, DifferentiableAt ℂ (fun y ↦ T y v) x) ∧ ∀ u v : V, covDerivEndo Γ T x u v = 0

/-- Defining equivalence for `IsParallelEndo`. -/
theorem isParallelEndo_iff (Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V) (T : V → Module.End ℂ V) (U : Set V) :
    IsParallelEndo Γ T U ↔ ∀ x ∈ U, (∀ v : V, DifferentiableAt ℂ (fun y ↦ T y v) x) ∧
      ∀ u v : V, covDerivEndo Γ T x u v = 0 := by rfl

/-- Additivity of `IsParallelEndo` in the endomorphism field. -/
theorem IsParallelEndo.add {Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V} {T₁ T₂ : V → Module.End ℂ V}
    {U : Set V} (h₁ : IsParallelEndo Γ T₁ U) (h₂ : IsParallelEndo Γ T₂ U) :
    IsParallelEndo Γ (fun y ↦ T₁ y + T₂ y) U := fun x hx ↦
  ⟨fun v ↦ ((h₁ x hx).1 v).add ((h₂ x hx).1 v), fun u v ↦ by
    simp only [covDerivEndo_apply, LinearMap.add_apply, map_add]
    rw [show (fun y ↦ T₁ y v + T₂ y v) = fun y ↦ (fun z ↦ T₁ z v) y + (fun z ↦ T₂ z v) y from rfl,
      fderiv_fun_add ((h₁ x hx).1 v) ((h₂ x hx).1 v), add_apply]
    have hsum : covDerivEndo Γ T₁ x u v + covDerivEndo Γ T₂ x u v = 0 := by
      rw [(h₁ x hx).2 u v, (h₂ x hx).2 u v, add_zero]
    simp only [covDerivEndo_apply] at hsum; rw [← hsum]; abel⟩

/-- Scalar multiplication of `IsParallelEndo` in the endomorphism field. -/
theorem IsParallelEndo.smul {Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V} {T : V → Module.End ℂ V}
    {U : Set V} (hT : IsParallelEndo Γ T U) (c : ℂ) :
    IsParallelEndo Γ (fun y ↦ c • T y) U := fun x hx ↦
  ⟨fun v ↦ ((hT x hx).1 v).const_smul c, fun u v ↦ by
    simp only [covDerivEndo_apply, LinearMap.smul_apply, map_smul]
    rw [show (fun y ↦ c • T y v) = c • fun y ↦ T y v from rfl,
      ((hT x hx).1 v).hasFDerivAt.const_smul c |>.fderiv, smul_apply]
    have hz : c • covDerivEndo Γ T x u v = 0 := by rw [(hT x hx).2 u v, smul_zero]
    simp only [covDerivEndo_apply, smul_sub, smul_add] at hz; exact hz⟩

/-- Nijenhuis tensor `N_T(u, v) = (∂_{T u} T)(v) - (∂_{T v} T)(u) - T((∂_u T)(v) - (∂_v T)(u))`. -/
noncomputable def nijenhuis (T : V → Module.End ℂ V) (x u v : V) : V :=
  fderiv ℂ (fun y ↦ T y v) x (T x u) - fderiv ℂ (fun y ↦ T y u) x (T x v) -
    T x (fderiv ℂ (fun y ↦ T y v) x u - fderiv ℂ (fun y ↦ T y u) x v)

/-- Defining formula for `nijenhuis`. -/
theorem nijenhuis_def (T : V → Module.End ℂ V) (x u v : V) :
    nijenhuis T x u v = fderiv ℂ (fun y ↦ T y v) x (T x u) - fderiv ℂ (fun y ↦ T y u) x (T x v) -
      T x (fderiv ℂ (fun y ↦ T y v) x u - fderiv ℂ (fun y ↦ T y u) x v) := by rfl

@[simp, grind =] theorem nijenhuis_apply (T : V → Module.End ℂ V) (x u v : V) :
    nijenhuis T x u v = fderiv ℂ (fun y ↦ T y v) x (T x u) - fderiv ℂ (fun y ↦ T y u) x (T x v) -
      T x (fderiv ℂ (fun y ↦ T y v) x u - fderiv ℂ (fun y ↦ T y u) x v) := by rfl

/-- Skew-symmetry of `nijenhuis`. -/
theorem nijenhuis_swap (T : V → Module.End ℂ V) (x u v : V) :
    nijenhuis T x u v = -nijenhuis T x v u := by simp only [nijenhuis_apply, map_sub]; abel

/-- Additivity of `nijenhuis` in the first tangent argument. -/
theorem nijenhuis_add_left {T : V → Module.End ℂ V} {x : V}
    (hT : ∀ v : V, DifferentiableAt ℂ (fun y ↦ T y v) x) (u₁ u₂ v : V) :
    nijenhuis T x (u₁ + u₂) v = nijenhuis T x u₁ v + nijenhuis T x u₂ v := by
  simp only [nijenhuis_apply]
  rw [map_add, map_add, fderiv_endo_add hT, fderiv_endo_add hT, map_add]
  simp only [map_sub, map_add]; abel

/-- Scalar homogeneity of `nijenhuis` in the first tangent argument. -/
theorem nijenhuis_smul_left {T : V → Module.End ℂ V} {x : V}
    (hT : ∀ v : V, DifferentiableAt ℂ (fun y ↦ T y v) x) (c : ℂ) (u v : V) :
    nijenhuis T x (c • u) v = c • nijenhuis T x u v := by
  simp only [nijenhuis_apply]
  rw [map_smul (T x) c u, map_smul (fderiv ℂ (fun y ↦ T y v) x) c (T x u),
    fderiv_endo_smul hT, fderiv_endo_smul hT, map_smul (fderiv ℂ (fun y ↦ T y v) x) c u]
  simp only [← smul_sub, map_smul]

/-- Additivity of `nijenhuis` in the second tangent argument. -/
theorem nijenhuis_add_right {T : V → Module.End ℂ V} {x : V}
    (hT : ∀ v : V, DifferentiableAt ℂ (fun y ↦ T y v) x) (u v₁ v₂ : V) :
    nijenhuis T x u (v₁ + v₂) = nijenhuis T x u v₁ + nijenhuis T x u v₂ := by
  rw [nijenhuis_swap, nijenhuis_add_left hT, neg_add, ← nijenhuis_swap, ← nijenhuis_swap]

/-- Scalar homogeneity of `nijenhuis` in the second tangent argument. -/
theorem nijenhuis_smul_right {T : V → Module.End ℂ V} {x : V}
    (hT : ∀ v : V, DifferentiableAt ℂ (fun y ↦ T y v) x) (c : ℂ) (u v : V) :
    nijenhuis T x u (c • v) = c • nijenhuis T x u v := by
  rw [nijenhuis_swap, nijenhuis_smul_left hT, ← smul_neg, ← nijenhuis_swap]

private lemma bilin_skew_adjoint_of_sq_neg_one {g : LinearMap.BilinForm ℂ V}
    (T : Module.End ℂ V) (hsq : ∀ u, T (T u) = -u)
    (hpres : ∀ u v, g (T u) (T v) = g u v) (u v : V) : g (T u) v = -g u (T v) := by
  rw [← hpres (T u) v, hsq, g.neg_left]

private lemma bilin_compLeft_isAlt {g : LinearMap.BilinForm ℂ V} (hs : g.IsSymm)
    (T : Module.End ℂ V) (hsq : ∀ u, T (T u) = -u)
    (hpres : ∀ u v, g (T u) (T v) = g u v) : (g.compLeft T).IsAlt := fun u ↦ by
  have h2 : (2 : ℂ) * g (T u) u = 0 := by
    rw [two_mul]; nth_rw 2 [hs.eq (T u) u]
    rw [bilin_skew_adjoint_of_sq_neg_one T hsq hpres u u, neg_add_cancel]
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma nijenhuis_eq_covDerivEndo {Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V} (T : V → Module.End ℂ V)
    {U : Set V} (hTF : IsTorsionFreeCoordConn Γ U) {x : V} (hx : x ∈ U) (v w : V) :
    nijenhuis T x v w = covDerivEndo Γ T x (T x v) w - covDerivEndo Γ T x (T x w) v -
      T x (covDerivEndo Γ T x v w - covDerivEndo Γ T x w v) := by
  simp only [nijenhuis_apply, covDerivEndo_apply, map_sub, map_add,
    hTF x hx (T x v) (T x w), hTF x hx (T x v) w, hTF x hx (T x w) v, hTF x hx v w]; abel

end ConnDefs

section FiniteDimConn

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- Product-rule formula for the metric-compatible covariant derivative along `X` of `g(Y, Z)`. -/
theorem covDerivCoord_metricCompatible {g : V → LinearMap.BilinForm ℂ V}
    {Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V} {U : Set V} (hMC : IsMetricCompatibleCoordConn g Γ U)
    {x : V} (hx : x ∈ U) {X Y Z : V → V}
    (hY : DifferentiableAt ℂ Y x) (hZ : DifferentiableAt ℂ Z x) :
    fderiv ℂ (fun y ↦ g y (Y y) (Z y)) x (X x) =
      g x (covDerivCoord Γ X Y x) (Z x) + g x (Y x) (covDerivCoord Γ X Z x) := by
  rw [fderiv_bilin_apply_coordinate_connection (hMC x hx).1 hY hZ (X x),
    (hMC x hx).2 (X x) (Y x) (Z x)]
  simp only [covDerivCoord_apply, map_add, LinearMap.add_apply]; abel

/-- Koszul trilinear dual functional on `V`, agreeing with `koszulRHS g x u v w`. -/
noncomputable def koszulDual (g : V → LinearMap.BilinForm ℂ V) (x : V) :
    V →ₗ[ℂ] V →ₗ[ℂ] Module.Dual ℂ V :=
  let b := Module.finBasis ℂ V
  LinearMap.mk₂ ℂ
    (fun u v ↦
      { toFun := fun w ↦ ∑ i, ∑ j, ∑ k,
          b.coord i u * b.coord j v * b.coord k w * koszulRHS g x (b i) (b j) (b k)
        map_add' := fun _ _ ↦ by simp only [map_add, mul_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          simp only [map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring })
    (fun _ _ _ ↦ by ext; simp [map_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
        smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by ext; simp [map_add, mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
        smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Defining formula for `koszulDual`. -/
theorem koszulDual_def (g : V → LinearMap.BilinForm ℂ V) (x : V) :
    koszulDual g x =
      let b := Module.finBasis ℂ V
      LinearMap.mk₂ ℂ
        (fun u v ↦
          { toFun := fun w ↦ ∑ i, ∑ j, ∑ k,
              b.coord i u * b.coord j v * b.coord k w * koszulRHS g x (b i) (b j) (b k)
            map_add' := fun _ _ ↦ by simp only [map_add, mul_add, add_mul, Finset.sum_add_distrib]
            map_smul' := fun _ _ ↦ by
              simp only [map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ by ring })
        (fun _ _ _ ↦ by ext; simp [map_add, add_mul, Finset.sum_add_distrib])
        (fun _ _ _ ↦ by
          ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
            smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring)
        (fun _ _ _ ↦ by ext; simp [map_add, mul_add, add_mul, Finset.sum_add_distrib])
        (fun _ _ _ ↦ by
          ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
            smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring) := by rfl

@[simp, grind =] theorem koszulDual_apply (g : V → LinearMap.BilinForm ℂ V) (x u v w : V) :
    koszulDual g x u v w =
      let b := Module.finBasis ℂ V
      ∑ i, ∑ j, ∑ k,
        b.coord i u * b.coord j v * b.coord k w * koszulRHS g x (b i) (b j) (b k) := by rfl

private lemma koszulDual_apply_of_differentiable {g : V → LinearMap.BilinForm ℂ V} {x : V}
    (hg : ∀ a b : V, DifferentiableAt ℂ (fun y ↦ g y a b) x) (u v w : V) :
    koszulDual g x u v w = koszulRHS g x u v w := by
  let b := Module.finBasis ℂ V
  change (∑ i, ∑ j, ∑ k,
      b.coord i u * b.coord j v * b.coord k w * koszulRHS g x (b i) (b j) (b k)) =
    koszulRHS g x u v w
  conv_rhs => rw [← b.sum_repr u, ← b.sum_repr v, ← b.sum_repr w]
  rw [sum_linear (M := V) (N := ℂ) (fun a ↦ koszulRHS g x a _ _) (by simp [koszulRHS_apply])
    (fun _ _ ↦ koszulRHS_add_fst hg _ _ _ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [koszulRHS_smul_fst hg,
    sum_linear (M := V) (N := ℂ) (fun a ↦ koszulRHS g x (b i) a (∑ k, b.repr w k • b k))
      (by simp [koszulRHS_apply]) (fun _ _ ↦ koszulRHS_add_snd hg _ _ _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [koszulRHS_smul_snd hg, sum_linear (M := V) (N := ℂ) (fun a ↦ koszulRHS g x (b i) (b j) a)
      (by simp [koszulRHS_apply]) (fun _ _ ↦ koszulRHS_add_thd hg _ _ _ _)]
  simp_rw [Finset.mul_sum, koszulRHS_smul_thd hg]
  exact Finset.sum_congr rfl fun k _ ↦ by
    change b.repr u i * b.repr v j * b.repr w k * koszulRHS g x (b i) (b j) (b k) = _; ring

/-- Coordinate holomorphic Levi-Civita Christoffel symbol `leviCivitaGamma g x hNondeg`. -/
noncomputable def leviCivitaGamma (g : V → LinearMap.BilinForm ℂ V) (x : V)
    (hNondeg : (g x).Nondegenerate) : V →ₗ[ℂ] V →ₗ[ℂ] V :=
  { toFun := fun u ↦ ((g x).toDual hNondeg).symm.toLinearMap.comp (koszulDual g x u)
    map_add' := fun _ _ ↦ by ext; simp
    map_smul' := fun _ _ ↦ by ext; simp }

/-- Defining formula for `leviCivitaGamma`. -/
theorem leviCivitaGamma_def (g : V → LinearMap.BilinForm ℂ V) (x : V)
    (hNondeg : (g x).Nondegenerate) :
    leviCivitaGamma g x hNondeg =
      { toFun := fun u ↦ ((g x).toDual hNondeg).symm.toLinearMap.comp (koszulDual g x u)
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp } := by rfl

/-- Defining Koszul pairing identity for `leviCivitaGamma`. -/
theorem leviCivitaGamma_apply_right (g : V → LinearMap.BilinForm ℂ V) (x : V)
    (hNondeg : (g x).Nondegenerate) (u v w : V) :
    g x (leviCivitaGamma g x hNondeg u v) w = koszulDual g x u v w :=
  LinearMap.BilinForm.apply_toDual_symm_apply (B := g x) (hB := hNondeg) (koszulDual g x u v) w

/-- Symmetry of `leviCivitaGamma g x` for symmetric differentiable `g`. -/
theorem leviCivitaGamma_symm {g : V → LinearMap.BilinForm ℂ V} {U : Set V} (hU : IsOpen U)
    (hSymm : ∀ y ∈ U, (g y).IsSymm) {x : V} (hx : x ∈ U) (hNondeg : (g x).Nondegenerate)
    (hg : ∀ a b : V, DifferentiableAt ℂ (fun y ↦ g y a b) x) (u v : V) :
    leviCivitaGamma g x hNondeg u v = leviCivitaGamma g x hNondeg v u := by
  refine sub_eq_zero.mp (hNondeg.1 _ fun w ↦ ?_)
  have heq : (fun y ↦ g y u v) =ᶠ[𝓝 x] fun y ↦ g y v u := by
    filter_upwards [hU.mem_nhds hx] with y hy; exact (hSymm y hy).eq u v
  rw [LinearMap.BilinForm.sub_left, leviCivitaGamma_apply_right, leviCivitaGamma_apply_right,
    koszulDual_apply_of_differentiable hg, koszulDual_apply_of_differentiable hg,
    koszulRHS_apply, koszulRHS_apply, heq.fderiv_eq]; ring

/-- Metric compatibility of `leviCivitaGamma g x` for symmetric differentiable `g`. -/
theorem leviCivitaGamma_metricCompatible {g : V → LinearMap.BilinForm ℂ V} {U : Set V}
    (hU : IsOpen U) (hSymm : ∀ y ∈ U, (g y).IsSymm) {x : V} (hx : x ∈ U)
    (hNondeg : (g x).Nondegenerate) (hg : ∀ a b : V, DifferentiableAt ℂ (fun y ↦ g y a b) x)
    (u v w : V) :
    fderiv ℂ (fun y ↦ g y v w) x u =
      g x (leviCivitaGamma g x hNondeg u v) w + g x v (leviCivitaGamma g x hNondeg u w) := by
  have heq : (fun y ↦ g y w v) =ᶠ[𝓝 x] fun y ↦ g y v w := by
    filter_upwards [hU.mem_nhds hx] with y hy; exact (hSymm y hy).eq w v
  rw [(hSymm x hx).eq v (leviCivitaGamma g x hNondeg u w),
    leviCivitaGamma_apply_right, leviCivitaGamma_apply_right,
    koszulDual_apply_of_differentiable hg, koszulDual_apply_of_differentiable hg,
    koszulRHS_apply, koszulRHS_apply, heq.fderiv_eq]
  have h2c : (2 : ℂ) ≠ 0 := two_ne_zero; field_simp [h2c]; ring

/-- Existence and uniqueness on `U` of the coordinate holomorphic Levi-Civita connection `Γ`. -/
theorem existsUnique_leviCivitaGamma {g : V → LinearMap.BilinForm ℂ V} {U : Set V}
    (hU : IsOpen U) (hSymm : ∀ x ∈ U, (g x).IsSymm)
    (hNondeg : ∀ x ∈ U, (g x).Nondegenerate)
    (hDiff : ∀ x ∈ U, ∀ a b : V, DifferentiableAt ℂ (fun y ↦ g y a b) x) :
    ∃ Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V,
      IsTorsionFreeCoordConn Γ U ∧ IsMetricCompatibleCoordConn g Γ U ∧
        ∀ Γ' : V → V →ₗ[ℂ] V →ₗ[ℂ] V,
          IsTorsionFreeCoordConn Γ' U → IsMetricCompatibleCoordConn g Γ' U →
          ∀ x ∈ U, Γ' x = Γ x := by
  have hex : ∀ x : V, ∃ Γx : V →ₗ[ℂ] V →ₗ[ℂ] V,
      ∀ hx : x ∈ U, Γx = leviCivitaGamma g x (hNondeg x hx) := fun x ↦ by
    by_cases hx : x ∈ U
    · exact ⟨leviCivitaGamma g x (hNondeg x hx), fun _ ↦ rfl⟩
    · exact ⟨0, fun hx' ↦ absurd hx' hx⟩
  choose Γ hΓ using hex
  refine ⟨Γ, fun x hx u v ↦ ?_, fun x hx ↦ ⟨hDiff x hx, fun u v w ↦ ?_⟩, fun Γ' hTF' hMC' x hx ↦ ?_⟩
  · rw [hΓ x hx]; exact leviCivitaGamma_symm hU hSymm hx (hNondeg x hx) (hDiff x hx) u v
  · rw [hΓ x hx]
    exact leviCivitaGamma_metricCompatible hU hSymm hx (hNondeg x hx) (hDiff x hx) u v w
  · ext u v
    refine sub_eq_zero.mp ((hNondeg x hx).1 _ fun w ↦ ?_)
    rw [LinearMap.BilinForm.sub_left, apply_conn_eq_koszulRHS hSymm hTF' hMC' hx u v w,
      hΓ x hx, leviCivitaGamma_apply_right, koszulDual_apply_of_differentiable (hDiff x hx),
      sub_self]

/-- Evaluating the Nijenhuis tensor on differentiable vector fields `X, Y`. -/
theorem nijenhuis_vectorFields {T : V → Module.End ℂ V} {x : V}
    (hT : ∀ v : V, DifferentiableAt ℂ (fun y ↦ T y v) x) {X Y : V → V}
    (hX : DifferentiableAt ℂ X x) (hY : DifferentiableAt ℂ Y x) :
    nijenhuis T x (X x) (Y x) =
      VectorField.lieBracket ℂ (fun y ↦ T y (X y)) (fun y ↦ T y (Y y)) x -
        T x (VectorField.lieBracket ℂ (fun y ↦ T y (X y)) Y x +
          VectorField.lieBracket ℂ X (fun y ↦ T y (Y y)) x) +
        T x (T x (VectorField.lieBracket ℂ X Y x)) := by
  change fderiv ℂ (fun y ↦ T y (Y x)) x (T x (X x)) -
      fderiv ℂ (fun y ↦ T y (X x)) x (T x (Y x)) -
      T x (fderiv ℂ (fun y ↦ T y (Y x)) x (X x) - fderiv ℂ (fun y ↦ T y (X x)) x (Y x)) =
    (fderiv ℂ (fun y ↦ T y (Y y)) x (T x (X x)) - fderiv ℂ (fun y ↦ T y (X y)) x (T x (Y x))) -
      T x ((fderiv ℂ Y x (T x (X x)) - fderiv ℂ (fun y ↦ T y (X y)) x (Y x)) +
        (fderiv ℂ (fun y ↦ T y (Y y)) x (X x) - fderiv ℂ X x (T x (Y x)))) +
      T x (T x (fderiv ℂ Y x (X x) - fderiv ℂ X x (Y x)))
  rw [fderiv_endo_apply hT hX, fderiv_endo_apply hT hX, fderiv_endo_apply hT hY,
    fderiv_endo_apply hT hY]; simp only [map_add, map_sub]; abel

/-- Nijenhuis tensor evaluated on local eigenfields `T(X) = μ₁ • X`, `T(Y) = μ₂ • Y` near `x`. -/
theorem nijenhuis_of_eigenfields {T : V → Module.End ℂ V} {x : V}
    (hT : ∀ v : V, DifferentiableAt ℂ (fun y ↦ T y v) x) {X Y : V → V}
    (hX : DifferentiableAt ℂ X x) (hY : DifferentiableAt ℂ Y x) {μ₁ μ₂ : ℂ}
    (hX_eig : (fun y ↦ T y (X y)) =ᶠ[𝓝 x] fun y ↦ μ₁ • X y)
    (hY_eig : (fun y ↦ T y (Y y)) =ᶠ[𝓝 x] fun y ↦ μ₂ • Y y)
    (hSq : T x (T x (VectorField.lieBracket ℂ X Y x)) = -VectorField.lieBracket ℂ X Y x) :
    nijenhuis T x (X x) (Y x) = (μ₁ * μ₂ - 1) • VectorField.lieBracket ℂ X Y x -
      (μ₁ + μ₂) • T x (VectorField.lieBracket ℂ X Y x) := by
  have hfd_smul : ∀ (μ : ℂ) {Z : V → V}, DifferentiableAt ℂ Z x →
      (fun y ↦ T y (Z y)) =ᶠ[𝓝 x] (fun y ↦ μ • Z y) →
      ∀ w, fderiv ℂ (fun y ↦ T y (Z y)) x w = μ • fderiv ℂ Z x w := fun μ Z hZ heq w ↦ by
    rw [heq.fderiv_eq, show (fun y ↦ μ • Z y) = μ • Z from rfl,
      (hZ.hasFDerivAt.const_smul μ).fderiv, smul_apply]
  have hbr1 : VectorField.lieBracket ℂ (fun y ↦ T y (X y)) (fun y ↦ T y (Y y)) x =
      (μ₁ * μ₂) • VectorField.lieBracket ℂ X Y x := by
    change fderiv ℂ (fun y ↦ T y (Y y)) x (T x (X x)) -
        fderiv ℂ (fun y ↦ T y (X y)) x (T x (Y x)) = _
    rw [hfd_smul μ₂ hY hY_eig, hfd_smul μ₁ hX hX_eig, hX_eig.eq_of_nhds, hY_eig.eq_of_nhds]
    change μ₂ • fderiv ℂ Y x (μ₁ • X x) - μ₁ • fderiv ℂ X x (μ₂ • Y x) =
      (μ₁ * μ₂) • (fderiv ℂ Y x (X x) - fderiv ℂ X x (Y x))
    simp only [map_smul]; module
  have hbr2 : VectorField.lieBracket ℂ (fun y ↦ T y (X y)) Y x =
      μ₁ • VectorField.lieBracket ℂ X Y x := by
    change fderiv ℂ Y x (T x (X x)) - fderiv ℂ (fun y ↦ T y (X y)) x (Y x) =
      μ₁ • (fderiv ℂ Y x (X x) - fderiv ℂ X x (Y x))
    rw [hX_eig.eq_of_nhds, hfd_smul μ₁ hX hX_eig]; simp only [map_smul]; module
  have hbr3 : VectorField.lieBracket ℂ X (fun y ↦ T y (Y y)) x =
      μ₂ • VectorField.lieBracket ℂ X Y x := by
    change fderiv ℂ (fun y ↦ T y (Y y)) x (X x) - fderiv ℂ X x (T x (Y x)) =
      μ₂ • (fderiv ℂ Y x (X x) - fderiv ℂ X x (Y x))
    rw [hY_eig.eq_of_nhds, hfd_smul μ₂ hY hY_eig]; simp only [map_smul]; module
  rw [nijenhuis_vectorFields hT hX hY, hbr1, hbr2, hbr3, hSq, map_add, map_smul, map_smul]; module

private lemma g_covDerivEndo_skew {g : V → LinearMap.BilinForm ℂ V}
    {Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V} {T : V → Module.End ℂ V} {U : Set V}
    (hU : IsOpen U) (hSymm : ∀ y ∈ U, (g y).IsSymm)
    (hMC : IsMetricCompatibleCoordConn g Γ U)
    (hT : ∀ y ∈ U, ∀ v : V, DifferentiableAt ℂ (fun z ↦ T z v) y)
    (hSq : ∀ y ∈ U, ∀ v : V, T y (T y v) = -v)
    (hPres : ∀ y ∈ U, ∀ u v : V, g y (T y u) (T y v) = g y u v)
    {x : V} (hx : x ∈ U) (a b c : V) :
    g x (covDerivEndo Γ T x a b) c = -g x (covDerivEndo Γ T x a c) b := by
  have hSkew : (fun y ↦ g y (T y b) c + g y b (T y c)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simp [bilin_skew_adjoint_of_sq_neg_one (T y) (hSq y hy) (hPres y hy) b c]
  have hfd : fderiv ℂ (fun y ↦ g y (T y b) c + g y b (T y c)) x a = 0 := by
    rw [hSkew.fderiv_eq]; simp
  rw [fderiv_fun_add
      (differentiableAt_bilin_apply (hMC x hx).1 (hT x hx b) (differentiableAt_const c))
      (differentiableAt_bilin_apply (hMC x hx).1 (differentiableAt_const b) (hT x hx c)),
    add_apply,
    fderiv_bilin_apply_coordinate_connection (hMC x hx).1 (hT x hx b) (differentiableAt_const c) a,
    fderiv_bilin_apply_coordinate_connection (hMC x hx).1 (differentiableAt_const b) (hT x hx c) a,
    (hMC x hx).2 a (T x b) c, (hMC x hx).2 a b (T x c),
    show fderiv ℂ (fun _ : V ↦ c) x a = 0 from by simp,
    show fderiv ℂ (fun _ : V ↦ b) x a = 0 from by simp] at hfd
  simp only [map_zero, LinearMap.zero_apply, add_zero] at hfd
  have hskew1 := bilin_skew_adjoint_of_sq_neg_one (T x) (hSq x hx) (hPres x hx) (Γ x a b) c
  have hskew2 := bilin_skew_adjoint_of_sq_neg_one (T x) (hSq x hx) (hPres x hx) b (Γ x a c)
  rw [(hSymm x hx).eq b (Γ x a (T x c)), (hSymm x hx).eq b (fderiv ℂ (fun y ↦ T y c) x a),
    hskew2] at hfd
  simp only [covDerivEndo_apply, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
  rw [hskew1, (hSymm x hx).eq (T x (Γ x a c)) b]; linear_combination hfd

private lemma covDerivEndo_anticomm {Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V} {T : V → Module.End ℂ V}
    {U : Set V} (hU : IsOpen U) (hT : ∀ y ∈ U, ∀ v : V, DifferentiableAt ℂ (fun z ↦ T z v) y)
    (hSq : ∀ y ∈ U, ∀ v : V, T y (T y v) = -v) {x : V} (hx : x ∈ U) (a b : V) :
    covDerivEndo Γ T x a (T x b) = -T x (covDerivEndo Γ T x a b) := by
  have hEq : (fun y ↦ T y (T y b)) =ᶠ[𝓝 x] fun _ ↦ -b := by
    filter_upwards [hU.mem_nhds hx] with y hy; exact hSq y hy b
  have hfd : fderiv ℂ (fun y ↦ T y (T y b)) x a = 0 := by rw [hEq.fderiv_eq]; simp
  rw [fderiv_endo_apply (hT x hx) (hT x hx b) a] at hfd
  simp only [covDerivEndo_apply, map_sub, map_add, hSq x hx, map_neg]
  rw [show fderiv ℂ (fun y ↦ T y (T x b)) x a = -T x (fderiv ℂ (fun y ↦ T y b) x a) from
    eq_neg_of_add_eq_zero_left hfd]; abel

private lemma coordExteriorDeriv_compLeft_eq {g : V → LinearMap.BilinForm ℂ V}
    {Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V} {T : V → Module.End ℂ V} {U : Set V}
    (hSymm : ∀ y ∈ U, (g y).IsSymm) (hTF : IsTorsionFreeCoordConn Γ U)
    (hMC : IsMetricCompatibleCoordConn g Γ U)
    (hT : ∀ y ∈ U, ∀ v : V, DifferentiableAt ℂ (fun z ↦ T z v) y)
    (hSq : ∀ y ∈ U, ∀ v : V, T y (T y v) = -v)
    (hPres : ∀ y ∈ U, ∀ u v : V, g y (T y u) (T y v) = g y u v)
    {x : V} (hx : x ∈ U) (u v w : V) :
    coordExteriorDeriv (fun y ↦ (g y).compLeft (T y)) x u v w =
      g x (covDerivEndo Γ T x u v) w + g x (covDerivEndo Γ T x v w) u +
        g x (covDerivEndo Γ T x w u) v := by
  have hterm : ∀ a b c : V,
      fderiv ℂ (fun y ↦ g y (T y b) c) x a =
        g x (covDerivEndo Γ T x a b) c + g x (T x b) (Γ x a c) + g x (T x (Γ x a b)) c :=
    fun a b c ↦ by
      rw [fderiv_bilin_apply_coordinate_connection (hMC x hx).1 (hT x hx b)
          (differentiableAt_const c) a,
        (hMC x hx).2 a (T x b) c, show fderiv ℂ (fun _ : V ↦ c) x a = 0 from by simp,
        map_zero, add_zero]
      simp only [covDerivEndo_apply, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
      abel
  have hcancel : ∀ p q r : V, g x (T x p) (Γ x q r) + g x (T x (Γ x r q)) p = 0 := fun p q r ↦ by
    rw [hTF x hx r q, (hSymm x hx).eq (T x (Γ x q r)) p,
      bilin_skew_adjoint_of_sq_neg_one (T x) (hSq x hx) (hPres x hx) p (Γ x q r)]; ring
  simp only [coordExteriorDeriv_apply, LinearMap.BilinForm.compLeft_apply]
  rw [hterm u v w, hterm v w u, hterm w u v]
  linear_combination hcancel v u w + hcancel w v u + hcancel u w v

/-- **Kobayashi–Nomizu Kähler–Nijenhuis identity**:
`2 * g x (∇_u T(v)) w = dΦ(u, v, w) - dΦ(u, T v, T w) + g x (N_T(v, w)) (T u)`. -/
theorem two_mul_covDerivEndo_of_conn {g : V → LinearMap.BilinForm ℂ V}
    {Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V} {T : V → Module.End ℂ V} {U : Set V} (hU : IsOpen U)
    (hSymm : ∀ y ∈ U, (g y).IsSymm) (hTF : IsTorsionFreeCoordConn Γ U)
    (hMC : IsMetricCompatibleCoordConn g Γ U)
    (hT : ∀ y ∈ U, ∀ v : V, DifferentiableAt ℂ (fun z ↦ T z v) y)
    (hSq : ∀ y ∈ U, ∀ v : V, T y (T y v) = -v)
    (hPres : ∀ y ∈ U, ∀ u v : V, g y (T y u) (T y v) = g y u v)
    {x : V} (hx : x ∈ U) (u v w : V) :
    2 * g x (covDerivEndo Γ T x u v) w =
      coordExteriorDeriv (fun y ↦ (g y).compLeft (T y)) x u v w -
        coordExteriorDeriv (fun y ↦ (g y).compLeft (T y)) x u (T x v) (T x w) +
        g x (nijenhuis T x v w) (T x u) := by
  have hd1 := coordExteriorDeriv_compLeft_eq hSymm hTF hMC hT hSq hPres hx u v w
  have hd2 := coordExteriorDeriv_compLeft_eq hSymm hTF hMC hT hSq hPres hx u (T x v) (T x w)
  have hSkew := g_covDerivEndo_skew hU hSymm hMC hT hSq hPres hx
  have hAnti := covDerivEndo_anticomm (Γ := Γ) hU hT hSq hx
  have h1 : g x (covDerivEndo Γ T x u (T x v)) (T x w) = -g x (covDerivEndo Γ T x u v) w := by
    rw [hAnti u v, map_neg, LinearMap.neg_apply, hPres x hx]
  have h2 : g x (covDerivEndo Γ T x (T x v) (T x w)) u =
      g x (covDerivEndo Γ T x (T x v) w) (T x u) := by
    rw [hAnti (T x v) w, map_neg, LinearMap.neg_apply,
      bilin_skew_adjoint_of_sq_neg_one (T x) (hSq x hx) (hPres x hx), neg_neg]
  have h3 : g x (covDerivEndo Γ T x (T x w) u) (T x v) =
      -g x (covDerivEndo Γ T x (T x w) v) (T x u) := by
    rw [hSkew (T x w) u (T x v), hAnti (T x w) v, map_neg, LinearMap.neg_apply, neg_neg,
      bilin_skew_adjoint_of_sq_neg_one (T x) (hSq x hx) (hPres x hx)]
  have h4 : ∀ a b : V, g x (covDerivEndo Γ T x a b) u =
      g x (T x (covDerivEndo Γ T x a b)) (T x u) := fun a b ↦ (hPres x hx _ _).symm
  have h5 : g x (covDerivEndo Γ T x w u) v = -g x (T x (covDerivEndo Γ T x w v)) (T x u) := by
    rw [hSkew w u v, h4 w v]
  rw [hd1, hd2, nijenhuis_eq_covDerivEndo T hTF hx v w]
  simp only [map_sub, LinearMap.sub_apply]; rw [h1, h2, h3, h4 v w, h5]; ring

/-- **Kähler–Nijenhuis parallelism equivalence**: a `g`-orthogonal almost-complex `T` is
`Γ`-parallel on `U` iff `(g ·).compLeft (T ·)` is closed on `U` and `nijenhuis T = 0` on `U`. -/
theorem isParallelEndo_leviCivita_iff {g : V → LinearMap.BilinForm ℂ V}
    {Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V} {T : V → Module.End ℂ V} {U : Set V} (hU : IsOpen U)
    (hSymm : ∀ y ∈ U, (g y).IsSymm) (hNondeg : ∀ y ∈ U, (g y).Nondegenerate)
    (hTF : IsTorsionFreeCoordConn Γ U) (hMC : IsMetricCompatibleCoordConn g Γ U)
    (hT : ∀ y ∈ U, ∀ v : V, DifferentiableAt ℂ (fun z ↦ T z v) y)
    (hSq : ∀ y ∈ U, ∀ v : V, T y (T y v) = -v)
    (hPres : ∀ y ∈ U, ∀ u v : V, g y (T y u) (T y v) = g y u v) :
    IsParallelEndo Γ T U ↔
      IsClosedCoordTwoForm (fun y ↦ (g y).compLeft (T y)) U ∧
        ∀ x ∈ U, ∀ u v : V, nijenhuis T x u v = 0 := by
  constructor
  · intro hPar
    refine ⟨fun x hx ↦ ⟨bilin_compLeft_isAlt (hSymm x hx) (T x) (hSq x hx) (hPres x hx),
        fun u v ↦ ?_, fun u v w ↦ ?_⟩, fun x hx u v ↦ ?_⟩
    · simpa only [LinearMap.BilinForm.compLeft_apply] using
        differentiableAt_bilin_apply (hMC x hx).1 (hT x hx u) (differentiableAt_const v)
    · rw [coordExteriorDeriv_compLeft_eq hSymm hTF hMC hT hSq hPres hx u v w,
        (hPar x hx).2 u v, (hPar x hx).2 v w, (hPar x hx).2 w u]; simp
    · rw [nijenhuis_eq_covDerivEndo T hTF hx u v, (hPar x hx).2 (T x u) v,
        (hPar x hx).2 (T x v) u, (hPar x hx).2 u v, (hPar x hx).2 v u]; simp
  · rintro ⟨hClosed, hNij⟩ x hx
    refine ⟨hT x hx, fun u v ↦ (hNondeg x hx).1 _ fun w ↦ ?_⟩
    have h2 : 2 * g x (covDerivEndo Γ T x u v) w = 0 := by
      rw [two_mul_covDerivEndo_of_conn hU hSymm hTF hMC hT hSq hPres hx u v w,
        (hClosed x hx).2.2 u v w, (hClosed x hx).2.2 u (T x v) (T x w), hNij x hx v w]; simp
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

end FiniteDimConn

end LeviCivitaAndKahler

end PaperLib.JoyceStructure
