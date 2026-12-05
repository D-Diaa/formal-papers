module

public import PaperLib.Analysis.Sobolev.BoxBoundaryPoincare.Defs
public import PaperLib.Analysis.DiscreteHarmonic.SymmCube
public import PaperLib.Combinatorics.ElectricalNetwork.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Spectral Theory of the Discrete Neumann Laplacian on Symmetric Intervals and Cubes

Complete spectral decomposition of the discrete Neumann Laplacian on `S_{0,N} = {-N, ..., N}`
(`MeasureTheory.discreteSymmInterval 0 N`) and on `S_{0,N} = {-N, ..., N}^d`
(`MeasureTheory.discreteSymmCube 0 N`), providing the orthonormal Fourier-cosine basis underlying
finite-volume discrete Gaussian free fields with Neumann boundary conditions.

## Main declarations

* `PaperLib.ProbabilityTheory.neumannLaplacian1D`,
  `PaperLib.ProbabilityTheory.neumannPathNetwork`,
  `PaperLib.ProbabilityTheory.neumannPathNetwork_conductance`,
  `PaperLib.ProbabilityTheory.neumannPathNetwork_netCurrent`,
  `PaperLib.ProbabilityTheory.neumannDirichletForm1D`,
  `PaperLib.ProbabilityTheory.neumannDirichletForm1D_eq_resistorNetwork_dirichletForm`,
  `PaperLib.ProbabilityTheory.neumannDirichletForm1D_self_eq_dirichletEnergy`,
  `PaperLib.ProbabilityTheory.neumannDirichletForm1D_symm`,
  `PaperLib.ProbabilityTheory.neumannDirichletForm1D_self_nonneg`,
  `PaperLib.ProbabilityTheory.sum_mul_neumannLaplacian1D`,
  `PaperLib.ProbabilityTheory.sum_mul_neumannLaplacian1D_comm`,
  `PaperLib.ProbabilityTheory.neumannModeIndex`,
  `PaperLib.ProbabilityTheory.bijOn_neumannModeIndex`,
  `PaperLib.ProbabilityTheory.bijOn_neumannModeIndex_erase_zero`.
* `PaperLib.ProbabilityTheory.neumannEigenfun1D`,
  `PaperLib.ProbabilityTheory.neumannEigenval1D`,
  `PaperLib.ProbabilityTheory.neumannEigenval1D_pos`,
  `PaperLib.ProbabilityTheory.four_mul_sq_div_le_neumannEigenval1D`,
  `PaperLib.ProbabilityTheory.abs_neumannEigenfun1D_le`,
  `PaperLib.ProbabilityTheory.neumannLaplacian1D_neumannEigenfun1D`,
  `PaperLib.ProbabilityTheory.sum_neumannEigenfun1D_mul`,
  `PaperLib.ProbabilityTheory.sum_neumannEigenfun1D_mul_dual`,
  `PaperLib.ProbabilityTheory.neumannEigenfun1D_fourier_expand`,
  `PaperLib.ProbabilityTheory.sum_sq_neumannEigenfun1D_coeff`,
  `PaperLib.ProbabilityTheory.sum_neumannEigenval1D_mul_coeff_sq`.
* `PaperLib.ProbabilityTheory.neumannLaplacian`,
  `PaperLib.ProbabilityTheory.neumannEigenfun`,
  `PaperLib.ProbabilityTheory.neumannEigenval`,
  `PaperLib.ProbabilityTheory.neumannEigenval_pos`,
  `PaperLib.ProbabilityTheory.neumannEigenval_single`,
  `PaperLib.ProbabilityTheory.neumannEigenfun_single`,
  `PaperLib.ProbabilityTheory.abs_neumannEigenfun_le`,
  `PaperLib.ProbabilityTheory.sum_neumannEigenfun_mul`,
  `PaperLib.ProbabilityTheory.sum_neumannEigenfun_mul_dual`,
  `PaperLib.ProbabilityTheory.neumannEigenfun_fourier_expand`,
  `PaperLib.ProbabilityTheory.sum_sq_neumannEigenfun_coeff`,
  `PaperLib.ProbabilityTheory.neumannLaplacian_neumannEigenfun`,
  `PaperLib.ProbabilityTheory.sum_neumannEigenval_mul_coeff_sq`.
* `PaperLib.ProbabilityTheory.neumannCoordCoeff`,
  `PaperLib.ProbabilityTheory.coord_eq_phi0_pow_mul_sum_neumannEigenfun1D`,
  `PaperLib.ProbabilityTheory.coord_eq_sum_neumannCoordCoeff_mul_eigenfun`,
  `PaperLib.ProbabilityTheory.sum_neumannCoordCoeff_sq_mul_eigenval`,
  `PaperLib.ProbabilityTheory.sum_neumannCoordCoeff_sq_mul_eigenval_le`,
  `PaperLib.ProbabilityTheory.neumannEigenval_two_one_pos`,
  `PaperLib.ProbabilityTheory.neumannEigenval_two_one_zero`,
  `PaperLib.ProbabilityTheory.sum_neumannCoordCoeff_sq_mul_eigenval_two_one`.
-/

public section

open scoped BigOperators Matrix

namespace PaperLib.ProbabilityTheory

/-! ### Finite orthonormal basis helpers -/

private lemma sum_orthonormal_mul_dual {α : Type*} [DecidableEq α] (S : Finset α) {φ : α → α → ℝ}
    (horth : ∀ j ∈ S, ∀ j' ∈ S, ∑ x ∈ S, φ j x * φ j' x = if j = j' then 1 else 0)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) : ∑ j ∈ S, φ j x * φ j y = if x = y then 1 else 0 := by
  let U : Matrix ↥S ↥S ℝ := Matrix.of fun j z ↦ φ j.1 z.1
  have hUUT : U * Uᵀ = 1 := by
    ext j j'; simp only [U, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.one_apply, Finset.sum_coe_sort S (fun z ↦ φ j.1 z * φ j'.1 z),
      horth j.1 j.2 j'.1 j'.2, Subtype.ext_iff]
  have hUTU : Uᵀ * U = 1 := mul_eq_one_comm.mp hUUT
  have hxy := congr_fun (congr_fun hUTU ⟨x, hx⟩) ⟨y, hy⟩
  simp only [U, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply,
    Subtype.mk.injEq] at hxy
  rwa [Finset.sum_coe_sort S (fun j ↦ φ j x * φ j y)] at hxy

private lemma orthonormal_fourier_expand {α : Type*} [DecidableEq α] (S : Finset α) {φ : α → α → ℝ}
    (hdual : ∀ x ∈ S, ∀ y ∈ S, ∑ j ∈ S, φ j x * φ j y = if x = y then 1 else 0)
    (f : α → ℝ) {x : α} (hx : x ∈ S) : f x = ∑ j ∈ S, (∑ y ∈ S, f y * φ j y) * φ j x := by
  simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun y hy ↦ by rw [hdual y hy x hx]]; simp [hx]

private lemma sum_sq_orthonormal_coeff {α : Type*} [DecidableEq α] (S : Finset α) {φ : α → α → ℝ}
    (hdual : ∀ x ∈ S, ∀ y ∈ S, ∑ j ∈ S, φ j x * φ j y = if x = y then 1 else 0) (f : α → ℝ) :
    ∑ j ∈ S, (∑ x ∈ S, f x * φ j x) ^ 2 = ∑ x ∈ S, f x ^ 2 := by
  simp_rw [sq (∑ x ∈ S, f x * φ _ x), Finset.sum_mul_sum]
  rw [Finset.sum_comm]; conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.sum_congr rfl fun y hy ↦ show ∑ j ∈ S, (f x * φ j x) * (f y * φ j y) =
    f x * f y * (if x = y then 1 else 0) by
      rw [← hdual x hx y hy, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  simp [hx, sq]

private lemma sum_eigenval_mul_orthonormal_coeff_sq {α : Type*} [DecidableEq α] (S : Finset α)
    {z₀ : α} (hz₀ : z₀ ∈ S) {φ : α → α → ℝ} {lam : α → ℝ} {L : (α → ℝ) → α → ℝ} (hlam₀ : lam z₀ = 0)
    (hdual : ∀ x ∈ S, ∀ y ∈ S, ∑ j ∈ S, φ j x * φ j y = if x = y then 1 else 0)
    (hsym : ∀ f g : α → ℝ, ∑ x ∈ S, f x * L g x = ∑ x ∈ S, L f x * g x)
    (heig : ∀ j ∈ S, ∀ x ∈ S, L (φ j) x = lam j * φ j x) (f : α → ℝ) :
    ∑ j ∈ S.erase z₀, lam j * (∑ x ∈ S, f x * φ j x) ^ 2 = ∑ x ∈ S, f x * L f x := by
  rw [← add_zero (∑ j ∈ S.erase z₀, _), ← zero_mul ((∑ x ∈ S, f x * φ z₀ x) ^ 2), ← hlam₀, add_comm,
    Finset.add_sum_erase S (fun j ↦ lam j * (∑ x ∈ S, f x * φ j x) ^ 2) hz₀,
    Finset.sum_congr rfl fun j hj ↦ show lam j * (∑ x ∈ S, f x * φ j x) ^ 2 =
      (∑ x ∈ S, f x * φ j x) * (∑ y ∈ S, L f y * φ j y) by
      rw [show ∑ y ∈ S, L f y * φ j y = lam j * ∑ y ∈ S, f y * φ j y by
        rw [← hsym f (φ j), Finset.mul_sum]
        exact Finset.sum_congr rfl fun y hy ↦ by rw [heig j hj y hy]; ring, sq]; ring]
  simp_rw [Finset.sum_mul_sum]; rw [Finset.sum_comm]; conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.sum_congr rfl fun y hy ↦ show ∑ j ∈ S, (f x * φ j x) * (L f y * φ j y) =
    f x * L f y * (if x = y then 1 else 0) by
      rw [← hdual x hx y hy, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  simp [hx]

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-! ### 1. One-dimensional Neumann Laplacian, Dirichlet form, and mode index -/

/-- The one-dimensional discrete Neumann (graph) Laplacian on `S_{0,N} = {-N, ..., N}`:
`(Δ_N f)(x) = ∑_{y ∈ S_{0,N}, |x - y| = 1} (f x - f y)`. -/
def neumannLaplacian1D (N : ℕ) (f : ℤ → ℝ) (x : ℤ) : ℝ :=
  ∑ y ∈ (MeasureTheory.discreteSymmInterval 0 N).filter (fun y ↦ |x - y| = 1), (f x - f y)

theorem neumannLaplacian1D_def (N : ℕ) (f : ℤ → ℝ) (x : ℤ) :
    neumannLaplacian1D N f x =
      ∑ y ∈ (MeasureTheory.discreteSymmInterval 0 N).filter (fun y ↦ |x - y| = 1),
        (f x - f y) := by rfl

/-- Canonical unit-conductance path resistor network on `S_{0,N} = {-N, ..., N}`, with unit
conductance between nearest neighbors `|x - y| = 1` and zero elsewhere. -/
def neumannPathNetwork (N : ℕ) :
    ElectricalNetwork.ResistorNetwork ↥(MeasureTheory.discreteSymmInterval 0 N) where
  conductance x y := if |(x : ℤ) - y| = 1 then (1 : ℝ) else 0
  conductance_nonneg x y := by split_ifs <;> norm_num
  conductance_symm x y := by rw [abs_sub_comm]
  conductance_self x := by simp

/-- Edge conductance formula for `neumannPathNetwork`. -/
@[simp, grind =] theorem neumannPathNetwork_conductance (N : ℕ)
    (x y : ↥(MeasureTheory.discreteSymmInterval 0 N)) :
    (neumannPathNetwork N).conductance x y = if |(x : ℤ) - y| = 1 then 1 else 0 := by rfl

/-- The resistor-network net current of `neumannPathNetwork N` agrees with
`neumannLaplacian1D N` at every vertex `x ∈ S_{0,N}`. -/
theorem neumannPathNetwork_netCurrent (N : ℕ) (f : ℤ → ℝ) {x : ℤ}
    (hx : x ∈ MeasureTheory.discreteSymmInterval 0 N) :
    (neumannPathNetwork N).netCurrent (fun y ↦ f y.1) ⟨x, hx⟩ = neumannLaplacian1D N f x := by
  rw [ElectricalNetwork.ResistorNetwork.netCurrent_apply, neumannLaplacian1D_def,
    Finset.sum_filter, ← Finset.sum_coe_sort (MeasureTheory.discreteSymmInterval 0 N)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [neumannPathNetwork_conductance, ite_mul, one_mul, zero_mul]

/-- The one-dimensional discrete Neumann Dirichlet bilinear form on `S_{0,N} = {-N, ..., N}`,
defined canonically as the resistor-network Dirichlet form of `neumannPathNetwork N`. -/
noncomputable def neumannDirichletForm1D (N : ℕ) (f g : ℤ → ℝ) : ℝ :=
  (neumannPathNetwork N).dirichletForm (fun x ↦ f x.1) (fun x ↦ g x.1)

/-- Canonical identification of `neumannDirichletForm1D` with the resistor-network Dirichlet form
of `neumannPathNetwork`. -/
theorem neumannDirichletForm1D_eq_resistorNetwork_dirichletForm (N : ℕ) (f g : ℤ → ℝ) :
    neumannDirichletForm1D N f g =
      (neumannPathNetwork N).dirichletForm (fun x ↦ f x.1) (fun x ↦ g x.1) := by rfl

/-- Diagonal identification of `neumannDirichletForm1D` with the resistor-network Dirichlet energy
of `neumannPathNetwork`. -/
theorem neumannDirichletForm1D_self_eq_dirichletEnergy (N : ℕ) (f : ℤ → ℝ) :
    neumannDirichletForm1D N f f = (neumannPathNetwork N).dirichletEnergy (fun x ↦ f x.1) := by rfl

/-- Symmetry of the one-dimensional discrete Neumann Dirichlet bilinear form. -/
theorem neumannDirichletForm1D_symm (N : ℕ) (f g : ℤ → ℝ) :
    neumannDirichletForm1D N f g = neumannDirichletForm1D N g f :=
  (neumannPathNetwork N).dirichletForm_symm (fun x ↦ f x.1) (fun x ↦ g x.1)

/-- Nonnegativity of the one-dimensional discrete Neumann Dirichlet energy. -/
theorem neumannDirichletForm1D_self_nonneg (N : ℕ) (f : ℤ → ℝ) :
    0 ≤ neumannDirichletForm1D N f f :=
  (neumannPathNetwork N).dirichletEnergy_nonneg (fun x ↦ f x.1)

private lemma abs_sub_eq_one_iff (x y : ℤ) : |x - y| = 1 ↔ y = x - 1 ∨ y = x + 1 := by
  rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega

private lemma neumannLaplacian1D_eq_ite_add_ite (N : ℕ) (f : ℤ → ℝ) (x : ℤ) :
    neumannLaplacian1D N f x =
      (if x - 1 ∈ MeasureTheory.discreteSymmInterval 0 N then f x - f (x - 1) else 0) +
        (if x + 1 ∈ MeasureTheory.discreteSymmInterval 0 N then f x - f (x + 1) else 0) := by
  rw [neumannLaplacian1D_def, Finset.sum_filter, Finset.sum_congr rfl fun y _ ↦ show
      (if |x - y| = 1 then f x - f y else 0) =
        (if y = x - 1 then f x - f y else 0) + (if y = x + 1 then f x - f y else 0) by
    simp only [abs_sub_eq_one_iff]; rcases eq_or_ne y (x - 1) with rfl | h1
    · simp [show x - 1 ≠ x + 1 by omega]
    · rcases eq_or_ne y (x + 1) with rfl | h2 <;> simp [*]]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']

private lemma neumannLaplacian1D_of_ghost_reflection {N : ℕ} {f : ℤ → ℝ}
    (hleft : f (-(N : ℤ) - 1) = f (-(N : ℤ))) (hright : f ((N : ℤ) + 1) = f (N : ℤ)) {x : ℤ}
    (hx : x ∈ MeasureTheory.discreteSymmInterval 0 N) :
    neumannLaplacian1D N f x = 2 * f x - f (x - 1) - f (x + 1) := by
  rw [neumannLaplacian1D_eq_ite_add_ite]; rw [MeasureTheory.mem_discreteSymmInterval] at hx
  have hL : (if x - 1 ∈ MeasureTheory.discreteSymmInterval 0 N then f x - f (x - 1) else 0) =
      f x - f (x - 1) := by
    split_ifs with hxm; · rfl
    rw [MeasureTheory.mem_discreteSymmInterval] at hxm
    obtain rfl : x = -(N : ℤ) := by omega
    rw [hleft, sub_self]
  have hR : (if x + 1 ∈ MeasureTheory.discreteSymmInterval 0 N then f x - f (x + 1) else 0) =
      f x - f (x + 1) := by
    split_ifs with hxp; · rfl
    rw [MeasureTheory.mem_discreteSymmInterval] at hxp
    obtain rfl : x = (N : ℤ) := by omega
    rw [hright, sub_self]
  rw [hL, hR]; ring

/-- Discrete summation by parts on `S_{0,N}`: pairing `f` against `neumannLaplacian1D N g`
yields `neumannDirichletForm1D N f g`. -/
theorem sum_mul_neumannLaplacian1D (N : ℕ) (f g : ℤ → ℝ) :
    ∑ x ∈ MeasureTheory.discreteSymmInterval 0 N, f x * neumannLaplacian1D N g x =
      neumannDirichletForm1D N f g := by
  rw [neumannDirichletForm1D_eq_resistorNetwork_dirichletForm,
    (neumannPathNetwork N).dirichletForm_eq_sum_mul_netCurrent,
    ← Finset.sum_coe_sort (MeasureTheory.discreteSymmInterval 0 N)
      (fun x ↦ f x * neumannLaplacian1D N g x)]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [neumannPathNetwork_netCurrent N g x.2]

/-- Explicit nearest-neighbor edge-sum formula for `neumannDirichletForm1D`:
`ℰ_N(f, g) = ∑_{x = -N}^{N - 1} (f(x + 1) - f(x)) (g(x + 1) - g(x))`. -/
theorem neumannDirichletForm1D_def (N : ℕ) (f g : ℤ → ℝ) :
    neumannDirichletForm1D N f g =
      ∑ x ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), (f (x + 1) - f x) * (g (x + 1) - g x) := by
  rw [← sum_mul_neumannLaplacian1D]
  simp_rw [neumannLaplacian1D_eq_ite_add_ite, mul_add]; rw [Finset.sum_add_distrib]
  have h1 : ∑ x ∈ MeasureTheory.discreteSymmInterval 0 N,
      f x * (if x - 1 ∈ MeasureTheory.discreteSymmInterval 0 N then g x - g (x - 1) else 0) =
      ∑ u ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), f (u + 1) * (g (u + 1) - g u) := by
    simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_bij (fun x _ ↦ x - 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_
      (fun x _ ↦ by rw [show x - 1 + 1 = x by omega])
    · intro x hx
      simp only [Finset.mem_filter, MeasureTheory.mem_discreteSymmInterval, Finset.mem_Icc] at hx ⊢
      omega
    · intro u hu; refine ⟨u + 1, ?_, by omega⟩
      simp only [Finset.mem_filter, MeasureTheory.mem_discreteSymmInterval, Finset.mem_Icc] at hu ⊢
      omega
  have h2 : ∑ x ∈ MeasureTheory.discreteSymmInterval 0 N,
      f x * (if x + 1 ∈ MeasureTheory.discreteSymmInterval 0 N then g x - g (x + 1) else 0) =
      ∑ u ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), f u * (g u - g (u + 1)) := by
    simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]; congr 1; ext x
    simp only [Finset.mem_filter, MeasureTheory.mem_discreteSymmInterval, Finset.mem_Icc]; omega
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetry (self-adjointness) of `neumannLaplacian1D N` on `S_{0,N}`. -/
theorem sum_mul_neumannLaplacian1D_comm (N : ℕ) (f g : ℤ → ℝ) :
    ∑ x ∈ MeasureTheory.discreteSymmInterval 0 N, f x * neumannLaplacian1D N g x =
      ∑ x ∈ MeasureTheory.discreteSymmInterval 0 N, neumannLaplacian1D N f x * g x := by
  rw [Finset.sum_congr rfl fun x _ ↦ mul_comm (neumannLaplacian1D N f x) (g x),
    sum_mul_neumannLaplacian1D, sum_mul_neumannLaplacian1D, neumannDirichletForm1D_symm]

/-- Bijection from signed integer mode indices `j ∈ ℤ` to natural mode numbers `m ∈ ℕ`, mapping
`0 ↦ 0`, positive `j > 0` to odd `2j - 1`, and negative `j < 0` to even `-2j`. -/
def neumannModeIndex (j : ℤ) : ℕ :=
  if 0 < j then (2 * j - 1).toNat else (-2 * j).toNat

theorem neumannModeIndex_def (j : ℤ) :
    neumannModeIndex j = if 0 < j then (2 * j - 1).toNat else (-2 * j).toNat := by rfl

@[simp, grind =] theorem neumannModeIndex_zero : neumannModeIndex 0 = 0 := by
  simp [neumannModeIndex_def]

@[simp, grind =] theorem neumannModeIndex_eq_zero_iff {j : ℤ} :
    neumannModeIndex j = 0 ↔ j = 0 := by rw [neumannModeIndex_def]; split_ifs <;> omega

@[simp, grind =] theorem neumannModeIndex_pos_iff {j : ℤ} :
    0 < neumannModeIndex j ↔ j ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, neumannModeIndex_eq_zero_iff]

private def neumannModeIndexInv (m : ℕ) : ℤ :=
  if m % 2 = 1 then ((m : ℤ) + 1) / 2 else -((m : ℤ) / 2)

private lemma neumannModeIndex_leftInv (j : ℤ) : neumannModeIndexInv (neumannModeIndex j) = j := by
  rw [neumannModeIndex_def, neumannModeIndexInv]; split_ifs <;> omega

private lemma neumannModeIndex_rightInv (m : ℕ) : neumannModeIndex (neumannModeIndexInv m) = m := by
  rw [neumannModeIndexInv, neumannModeIndex_def]; split_ifs <;> omega

private lemma neumannModeIndex_injective : Function.Injective neumannModeIndex :=
  Function.LeftInverse.injective neumannModeIndex_leftInv

/-- `neumannModeIndex` maps `S_{0,N} = {-N, ..., N}` bijectively onto `{0, ..., 2N}`. -/
theorem bijOn_neumannModeIndex (N : ℕ) :
    Set.BijOn neumannModeIndex (MeasureTheory.discreteSymmInterval 0 N : Set ℤ)
      (Finset.range (2 * N + 1) : Set ℕ) := by
  refine ⟨fun j hj ↦ ?_, neumannModeIndex_injective.injOn, fun m hm ↦ ⟨neumannModeIndexInv m, ?_,
    neumannModeIndex_rightInv m⟩⟩
  · simp only [Finset.mem_coe, MeasureTheory.mem_discreteSymmInterval, Finset.mem_range,
      neumannModeIndex_def] at hj ⊢; split_ifs <;> omega
  · simp only [Finset.mem_coe, Finset.mem_range, MeasureTheory.mem_discreteSymmInterval,
      neumannModeIndexInv] at hm ⊢; split_ifs <;> omega

/-- `neumannModeIndex` maps `S_{0,N} \ {0}` bijectively onto `{1, ..., 2N}`. -/
theorem bijOn_neumannModeIndex_erase_zero (N : ℕ) :
    Set.BijOn neumannModeIndex ((MeasureTheory.discreteSymmInterval 0 N).erase 0 : Set ℤ)
      (Finset.Icc 1 (2 * N) : Set ℕ) := by
  refine ⟨fun j hj ↦ ?_, neumannModeIndex_injective.injOn, fun m hm ↦ ⟨neumannModeIndexInv m, ?_,
    neumannModeIndex_rightInv m⟩⟩
  · simp only [Finset.mem_coe, Finset.mem_erase, MeasureTheory.mem_discreteSymmInterval,
      Finset.mem_Icc, neumannModeIndex_def] at hj ⊢; split_ifs <;> omega
  · simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_erase,
      MeasureTheory.mem_discreteSymmInterval, neumannModeIndexInv] at hm ⊢; split_ifs <;> omega

/-! ### 2. One-dimensional DCT-II eigenfunctions and eigenvalues -/

/-- One-dimensional discrete Neumann (DCT-II) cosine eigenfunction on `S_{0,N}` for mode `j ∈ ℤ`:
constant `(2N + 1)^{-1/2}` at `j = 0`, and
`√(2 / (2N + 1)) cos(π m_j (x + N + 1/2) / (2N + 1))` for `j ≠ 0`. -/
noncomputable def neumannEigenfun1D (N : ℕ) (j x : ℤ) : ℝ :=
  if j = 0 then (2 * (N : ℝ) + 1) ^ (-(1 : ℝ) / 2)
  else Real.sqrt (2 / (2 * (N : ℝ) + 1)) *
    Real.cos (Real.pi * (neumannModeIndex j : ℝ) * ((x : ℝ) + (N : ℝ) + 1 / 2) /
      (2 * (N : ℝ) + 1))

theorem neumannEigenfun1D_def (N : ℕ) (j x : ℤ) :
    neumannEigenfun1D N j x =
      if j = 0 then (2 * (N : ℝ) + 1) ^ (-(1 : ℝ) / 2)
      else Real.sqrt (2 / (2 * (N : ℝ) + 1)) *
        Real.cos (Real.pi * (neumannModeIndex j : ℝ) * ((x : ℝ) + (N : ℝ) + 1 / 2) /
          (2 * (N : ℝ) + 1)) := by rfl

/-- One-dimensional discrete Neumann eigenvalue on `S_{0,N}` for mode `j ∈ ℤ`:
`0` at `j = 0`, and `4 sin^2(π m_j / (2 (2N + 1)))` for `j ≠ 0`. -/
noncomputable def neumannEigenval1D (N : ℕ) (j : ℤ) : ℝ :=
  if j = 0 then 0
  else 4 * Real.sin (Real.pi * (neumannModeIndex j : ℝ) / (2 * (2 * (N : ℝ) + 1))) ^ 2

theorem neumannEigenval1D_def (N : ℕ) (j : ℤ) :
    neumannEigenval1D N j =
      if j = 0 then 0
      else 4 * Real.sin (Real.pi * (neumannModeIndex j : ℝ) / (2 * (2 * (N : ℝ) + 1))) ^ 2 := by
  rfl

@[simp, grind =] theorem neumannEigenfun1D_zero (N : ℕ) (x : ℤ) :
    neumannEigenfun1D N 0 x = (2 * (N : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by simp [neumannEigenfun1D_def]

@[simp, grind =] theorem neumannEigenval1D_zero (N : ℕ) : neumannEigenval1D N 0 = 0 := by
  simp [neumannEigenval1D_def]

private lemma neumannAngle_bounds {N : ℕ} {j : ℤ}
    (hj : j ∈ (MeasureTheory.discreteSymmInterval 0 N).erase 0) :
    0 < Real.pi * (neumannModeIndex j : ℝ) / (2 * (2 * (N : ℝ) + 1)) ∧
      Real.pi * (neumannModeIndex j : ℝ) / (2 * (2 * (N : ℝ) + 1)) ≤ Real.pi / 2 := by
  have hm := (bijOn_neumannModeIndex_erase_zero N).mapsTo hj
  simp only [Finset.mem_coe, Finset.mem_Icc] at hm
  have hm1 : (1 : ℝ) ≤ (neumannModeIndex j : ℝ) := by exact_mod_cast hm.1
  have hm2 : (neumannModeIndex j : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hm.2
  refine ⟨div_pos (mul_pos Real.pi_pos (by linarith)) (by positivity), ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; nlinarith [Real.pi_pos]

/-- Every one-dimensional discrete Neumann eigenvalue is nonnegative. -/
theorem neumannEigenval1D_nonneg (N : ℕ) (j : ℤ) : 0 ≤ neumannEigenval1D N j := by
  rw [neumannEigenval1D_def]; split_ifs <;> positivity

/-- Every one-dimensional discrete Neumann eigenvalue is bounded above by `4`. -/
theorem neumannEigenval1D_le_four (N : ℕ) (j : ℤ) : neumannEigenval1D N j ≤ 4 := by
  rw [neumannEigenval1D_def]; split_ifs
  · norm_num
  · linarith [Real.sin_sq_le_one (Real.pi * (neumannModeIndex j : ℝ) / (2 * (2 * (N : ℝ) + 1)))]

/-- Every nonzero mode `j ∈ S_{0,N} \ {0}` has strictly positive eigenvalue
`0 < neumannEigenval1D N j`. -/
theorem neumannEigenval1D_pos {N : ℕ} {j : ℤ}
    (hj : j ∈ (MeasureTheory.discreteSymmInterval 0 N).erase 0) :
    0 < neumannEigenval1D N j := by
  obtain ⟨hθ0, hθ2⟩ := neumannAngle_bounds hj
  simp only [neumannEigenval1D_def, (Finset.mem_erase.mp hj).1, ↓reduceIte]
  have := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos]); positivity

/-- Jordan's lower bound for one-dimensional Neumann eigenvalues: for every `j ∈ S_{0,N}`,
`4 m_j^2 / (2N + 1)^2 ≤ neumannEigenval1D N j`. -/
theorem four_mul_sq_div_le_neumannEigenval1D {N : ℕ} {j : ℤ}
    (hj : j ∈ MeasureTheory.discreteSymmInterval 0 N) :
    4 * (neumannModeIndex j : ℝ) ^ 2 / (2 * (N : ℝ) + 1) ^ 2 ≤ neumannEigenval1D N j := by
  by_cases hj0 : j = 0
  · subst hj0; simp
  · obtain ⟨hθ0, hθ2⟩ := neumannAngle_bounds (Finset.mem_erase.mpr ⟨hj0, hj⟩)
    let θ : ℝ := Real.pi * (neumannModeIndex j : ℝ) / (2 * (2 * (N : ℝ) + 1))
    have hjordan : (neumannModeIndex j : ℝ) / (2 * (N : ℝ) + 1) ≤ Real.sin θ := by
      simpa [θ, Real.pi_ne_zero, mul_div_cancel_left₀] using
        (show (neumannModeIndex j : ℝ) / (2 * (N : ℝ) + 1) = 2 / Real.pi * θ by
          dsimp [θ]; have := Real.pi_ne_zero; field_simp).trans_le (Real.mul_le_sin hθ0.le hθ2)
    have hsq := pow_le_pow_left₀ (by positivity) hjordan 2
    simp only [neumannEigenval1D_def, hj0, ↓reduceIte]
    rw [show 4 * (neumannModeIndex j : ℝ) ^ 2 / (2 * (N : ℝ) + 1) ^ 2 =
      4 * ((neumannModeIndex j : ℝ) / (2 * (N : ℝ) + 1)) ^ 2 by rw [div_pow, mul_div_assoc]]
    exact mul_le_mul_of_nonneg_left hsq (by norm_num)

/-- Uniform `L^∞` bound on one-dimensional discrete Neumann eigenfunctions:
`|φ_j(x)| ≤ √(2 / (2N + 1))`. -/
theorem abs_neumannEigenfun1D_le (N : ℕ) (j x : ℤ) :
    |neumannEigenfun1D N j x| ≤ Real.sqrt (2 / (2 * (N : ℝ) + 1)) := by
  have hL : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  rw [neumannEigenfun1D_def]; split_ifs with hj0
  · rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hL.le, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_inv, abs_of_nonneg (Real.sqrt_nonneg _), ← one_div]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by norm_num) hL.le)
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)

private lemma neumannEigenfun1D_ghost_left (N : ℕ) (j : ℤ) :
    neumannEigenfun1D N j (-(N : ℤ) - 1) = neumannEigenfun1D N j (-(N : ℤ)) := by
  rw [neumannEigenfun1D_def, neumannEigenfun1D_def]; split_ifs with hj0; · rfl
  congr 1
  rw [show Real.pi * (neumannModeIndex j : ℝ) * (((-(N : ℤ) - 1 : ℤ) : ℝ) + (N : ℝ) + 1 / 2) /
      (2 * (N : ℝ) + 1) = -(Real.pi * (neumannModeIndex j : ℝ) *
        (((-(N : ℤ) : ℤ) : ℝ) + (N : ℝ) + 1 / 2) / (2 * (N : ℝ) + 1)) by push_cast; ring,
    Real.cos_neg]

private lemma neumannEigenfun1D_ghost_right (N : ℕ) (j : ℤ) :
    neumannEigenfun1D N j ((N : ℤ) + 1) = neumannEigenfun1D N j (N : ℤ) := by
  rw [neumannEigenfun1D_def, neumannEigenfun1D_def]; split_ifs with hj0; · rfl
  congr 1
  have hL : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
  let m : ℕ := neumannModeIndex j
  let β : ℝ := Real.pi * (m : ℝ) / (2 * (2 * (N : ℝ) + 1))
  have h1 : Real.pi * (m : ℝ) * ((((N : ℤ) + 1 : ℤ) : ℝ) + (N : ℝ) + 1 / 2) / (2 * (N : ℝ) + 1) =
      β + (m : ℝ) * Real.pi := by dsimp [β]; push_cast; field_simp; ring
  have h2 : Real.pi * (m : ℝ) * (((N : ℤ) : ℝ) + (N : ℝ) + 1 / 2) / (2 * (N : ℝ) + 1) =
      -β + (m : ℝ) * Real.pi := by dsimp [β]; push_cast; field_simp; ring
  rw [h1, h2, Real.cos_add_nat_mul_pi, Real.cos_add_nat_mul_pi, Real.cos_neg]

private lemma two_mul_cos_sub_cos_sub_sub_cos_add (α θ : ℝ) :
    2 * Real.cos α - Real.cos (α - θ) - Real.cos (α + θ) =
      4 * Real.sin (θ / 2) ^ 2 * Real.cos α := by
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
    rw [Real.cos_two_mul, Real.cos_sq']; ring
  rw [Real.cos_sub, Real.cos_add, hcos]; ring

/-- Exact one-dimensional Neumann eigenfunction identity: for `j, x ∈ S_{0,N}`,
`Δ_N (φ_j)(x) = λ_j φ_j(x)`. -/
theorem neumannLaplacian1D_neumannEigenfun1D {N : ℕ} {j x : ℤ}
    (hj : j ∈ MeasureTheory.discreteSymmInterval 0 N)
    (hx : x ∈ MeasureTheory.discreteSymmInterval 0 N) :
    neumannLaplacian1D N (neumannEigenfun1D N j) x =
      neumannEigenval1D N j * neumannEigenfun1D N j x := by
  rcases Nat.eq_zero_or_pos N with rfl | _hN
  · rw [MeasureTheory.discreteSymmInterval_zero, Finset.mem_singleton] at hj hx
    subst hj hx; simp [neumannLaplacian1D_def]
  · rw [neumannLaplacian1D_of_ghost_reflection (neumannEigenfun1D_ghost_left N j)
      (neumannEigenfun1D_ghost_right N j) hx]
    by_cases hj0 : j = 0
    · subst hj0; simp only [neumannEigenfun1D_zero, neumannEigenval1D_zero, zero_mul]; ring
    · simp only [neumannEigenfun1D_def, neumannEigenval1D_def, hj0, ↓reduceIte]
      let L : ℝ := 2 * (N : ℝ) + 1
      let m : ℕ := neumannModeIndex j
      let α : ℝ := Real.pi * (m : ℝ) * ((x : ℝ) + (N : ℝ) + 1 / 2) / L
      let θ : ℝ := Real.pi * (m : ℝ) / L
      rw [show Real.pi * (m : ℝ) * (((x - 1 : ℤ) : ℝ) + (N : ℝ) + 1 / 2) / L = α - θ by
          dsimp [α, θ]; push_cast; ring,
        show Real.pi * (m : ℝ) * (((x + 1 : ℤ) : ℝ) + (N : ℝ) + 1 / 2) / L = α + θ by
          dsimp [α, θ]; push_cast; ring,
        ← show θ / 2 = Real.pi * (m : ℝ) / (2 * L) by dsimp [θ]; rw [div_div, mul_comm L 2],
        show 2 * (Real.sqrt (2 / L) * Real.cos α) - Real.sqrt (2 / L) * Real.cos (α - θ) -
            Real.sqrt (2 / L) * Real.cos (α + θ) =
          Real.sqrt (2 / L) * (2 * Real.cos α - Real.cos (α - θ) - Real.cos (α + θ)) by ring,
        two_mul_cos_sub_cos_sub_sub_cos_add]; ring

private lemma neumannEigenval1D_injOn (N : ℕ) :
    Set.InjOn (neumannEigenval1D N) (MeasureTheory.discreteSymmInterval 0 N : Set ℤ) := by
  intro j₁ hj₁ j₂ hj₂ heq; by_contra hne
  by_cases h1 : j₁ = 0
  · subst h1; linarith [neumannEigenval1D_pos (Finset.mem_erase.mpr ⟨Ne.symm hne,
      Finset.mem_coe.mp hj₂⟩), (neumannEigenval1D_zero N).symm.trans heq]
  · by_cases h2 : j₂ = 0
    · subst h2; linarith [neumannEigenval1D_pos (Finset.mem_erase.mpr ⟨h1,
        Finset.mem_coe.mp hj₁⟩), heq.trans (neumannEigenval1D_zero N)]
    · obtain ⟨hθ₁_pos, hθ₁_le⟩ := neumannAngle_bounds (Finset.mem_erase.mpr ⟨h1, hj₁⟩)
      obtain ⟨hθ₂_pos, hθ₂_le⟩ := neumannAngle_bounds (Finset.mem_erase.mpr ⟨h2, hj₂⟩)
      simp only [neumannEigenval1D_def, h1, h2, ↓reduceIte] at heq
      let θ₁ : ℝ := Real.pi * (neumannModeIndex j₁ : ℝ) / (2 * (2 * (N : ℝ) + 1))
      let θ₂ : ℝ := Real.pi * (neumannModeIndex j₂ : ℝ) / (2 * (2 * (N : ℝ) + 1))
      have := Real.sin_pos_of_pos_of_lt_pi hθ₁_pos (by linarith [Real.pi_pos])
      have := Real.sin_pos_of_pos_of_lt_pi hθ₂_pos (by linarith [Real.pi_pos])
      have hθ_eq : θ₁ = θ₂ := Real.strictMonoOn_sin.injOn
        ⟨by linarith [Real.pi_pos], hθ₁_le⟩ ⟨by linarith [Real.pi_pos], hθ₂_le⟩ (by nlinarith)
      have hL : (2 * (2 * (N : ℝ) + 1)) ≠ 0 := by positivity
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      exact hne (neumannModeIndex_injective (Nat.cast_injective
        (by dsimp [θ₁, θ₂] at hθ_eq; field_simp at hθ_eq; exact hθ_eq)))

private lemma sum_range_cos_odd_mul {N m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * N) :
    ∑ r ∈ Finset.range (2 * N + 1),
      Real.cos ((2 * (r : ℝ) + 1) * (Real.pi * (m : ℝ) / (2 * (N : ℝ) + 1))) = 0 := by
  let L : ℝ := 2 * (N : ℝ) + 1
  let ω : ℝ := Real.pi * (m : ℝ) / L
  have hL : 0 < L := by positivity
  have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm2' : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hm2
  have hsin_ne : Real.sin ω ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi
    (div_pos (mul_pos Real.pi_pos (by linarith)) hL)
    ((div_lt_iff₀ hL).mpr (by dsimp [L]; nlinarith [Real.pi_pos]))).ne'
  have hmul : 2 * Real.sin ω *
      ∑ r ∈ Finset.range (2 * N + 1), Real.cos ((2 * (r : ℝ) + 1) * ω) = 0 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun (r : ℕ) _ ↦ show
        2 * Real.sin ω * Real.cos ((2 * (r : ℝ) + 1) * ω) =
          Real.sin (2 * ((r + 1 : ℕ) : ℝ) * ω) - Real.sin (2 * (r : ℝ) * ω) by
      rw [show 2 * ((r + 1 : ℕ) : ℝ) * ω = (2 * (r : ℝ) + 1) * ω + ω by push_cast; ring,
        show 2 * (r : ℝ) * ω = (2 * (r : ℝ) + 1) * ω - ω by ring, Real.sin_add, Real.sin_sub]
      ring, Finset.sum_range_sub (fun r : ℕ ↦ Real.sin (2 * (r : ℝ) * ω)) (2 * N + 1),
      show 2 * ((2 * N + 1 : ℕ) : ℝ) * ω = 0 + (m : ℝ) * (2 * Real.pi) by
        dsimp [ω, L]; push_cast; have := hL.ne'; field_simp; ring,
      Real.sin_add_nat_mul_two_pi]; simp
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hsin_ne)

/-- Exact orthonormality of the one-dimensional discrete Neumann eigenfunctions on `S_{0,N}`:
`∑_{x ∈ S_{0,N}} φ_j(x) φ_{j'}(x) = δ_{j, j'}`. -/
theorem sum_neumannEigenfun1D_mul {N : ℕ} {j j' : ℤ}
    (hj : j ∈ MeasureTheory.discreteSymmInterval 0 N)
    (hj' : j' ∈ MeasureTheory.discreteSymmInterval 0 N) :
    ∑ x ∈ MeasureTheory.discreteSymmInterval 0 N,
      neumannEigenfun1D N j x * neumannEigenfun1D N j' x = if j = j' then 1 else 0 := by
  by_cases hjj' : j = j'
  · subst hjj'; simp only [↓reduceIte]
    have hL : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
    by_cases hj0 : j = 0
    · subst hj0
      rw [Finset.sum_congr rfl fun x _ ↦ show neumannEigenfun1D N 0 x * neumannEigenfun1D N 0 x =
        (2 * (N : ℝ) + 1)⁻¹ by rw [neumannEigenfun1D_zero, ← sq, ← Real.rpow_mul_natCast hL.le,
          show -(1 : ℝ) / 2 * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one],
        Finset.sum_const, MeasureTheory.card_discreteSymmInterval, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      exact mul_inv_cancel₀ hL.ne'
    · have hm := (bijOn_neumannModeIndex_erase_zero N).mapsTo (Finset.mem_erase.mpr ⟨hj0, hj⟩)
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm
      let L : ℝ := 2 * (N : ℝ) + 1
      let m : ℕ := neumannModeIndex j
      have hbij : ∑ x ∈ MeasureTheory.discreteSymmInterval 0 N,
            neumannEigenfun1D N j x * neumannEigenfun1D N j x =
          ∑ r ∈ Finset.range (2 * N + 1), neumannEigenfun1D N j ((r : ℤ) - (N : ℤ)) *
            neumannEigenfun1D N j ((r : ℤ) - (N : ℤ)) := by
        symm; refine Finset.sum_bij (fun r _ ↦ (r : ℤ) - (N : ℤ)) ?_ (fun _ _ _ _ h ↦ by omega) ?_
          (fun _ _ ↦ rfl)
        · intro r hr; simp only [Finset.mem_range, MeasureTheory.mem_discreteSymmInterval] at hr ⊢
          omega
        · intro x hx; rw [MeasureTheory.mem_discreteSymmInterval] at hx
          exact ⟨(x + (N : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
      rw [hbij, Finset.sum_congr rfl fun (r : ℕ) _ ↦ show
          neumannEigenfun1D N j ((r : ℤ) - (N : ℤ)) * neumannEigenfun1D N j ((r : ℤ) - (N : ℤ)) =
            (1 + Real.cos ((2 * (r : ℝ) + 1) * (Real.pi * (m : ℝ) / L))) / L by
        simp only [neumannEigenfun1D_def, hj0, ↓reduceIte]
        let γ : ℝ := Real.pi * (m : ℝ) * ((((r : ℤ) - (N : ℤ) : ℤ) : ℝ) + (N : ℝ) + 1 / 2) / L
        rw [show (Real.sqrt (2 / L) * Real.cos γ) * (Real.sqrt (2 / L) * Real.cos γ) =
          Real.sqrt (2 / L) ^ 2 * Real.cos γ ^ 2 by ring, Real.sq_sqrt (by positivity),
          Real.cos_sq, show 2 * γ = (2 * (r : ℝ) + 1) * (Real.pi * (m : ℝ) / L) by
            dsimp [γ]; push_cast; ring]; ring]
      simp_rw [add_div]
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
        sum_range_cos_odd_mul hm.1 hm.2, zero_div, add_zero, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      exact div_self hL.ne'
  · simp only [hjj', ↓reduceIte]
    let S := MeasureTheory.discreteSymmInterval 0 N
    have hcomm := sum_mul_neumannLaplacian1D_comm N (neumannEigenfun1D N j) (neumannEigenfun1D N j')
    have hlhs : ∑ x ∈ S, neumannEigenfun1D N j x * neumannLaplacian1D N (neumannEigenfun1D N j') x =
        neumannEigenval1D N j' * ∑ x ∈ S, neumannEigenfun1D N j x * neumannEigenfun1D N j' x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x hx ↦ by
        rw [neumannLaplacian1D_neumannEigenfun1D hj' hx]; ring
    have hrhs : ∑ x ∈ S, neumannLaplacian1D N (neumannEigenfun1D N j) x * neumannEigenfun1D N j' x =
        neumannEigenval1D N j * ∑ x ∈ S, neumannEigenfun1D N j x * neumannEigenfun1D N j' x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x hx ↦ by
        rw [neumannLaplacian1D_neumannEigenfun1D hj hx]; ring
    rw [hlhs, hrhs] at hcomm
    have hdiff : (neumannEigenval1D N j' - neumannEigenval1D N j) *
        ∑ x ∈ S, neumannEigenfun1D N j x * neumannEigenfun1D N j' x = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr fun heq ↦
      hjj' (neumannEigenval1D_injOn N hj hj' heq.symm))

/-- Dual completeness (resolution of the identity) of `neumannEigenfun1D` on `S_{0,N}`:
`∑_{j ∈ S_{0,N}} φ_j(x) φ_j(y) = δ_{x, y}`. -/
theorem sum_neumannEigenfun1D_mul_dual {N : ℕ} {x y : ℤ}
    (hx : x ∈ MeasureTheory.discreteSymmInterval 0 N)
    (hy : y ∈ MeasureTheory.discreteSymmInterval 0 N) :
    ∑ j ∈ MeasureTheory.discreteSymmInterval 0 N,
      neumannEigenfun1D N j x * neumannEigenfun1D N j y = if x = y then 1 else 0 :=
  sum_orthonormal_mul_dual (MeasureTheory.discreteSymmInterval 0 N)
    (fun _ hj _ hj' ↦ sum_neumannEigenfun1D_mul hj hj') hx hy

/-- Discrete Fourier-cosine expansion of `f : ℤ → ℝ` on `S_{0,N}` in the Neumann eigenbasis. -/
theorem neumannEigenfun1D_fourier_expand {N : ℕ} (f : ℤ → ℝ) {x : ℤ}
    (hx : x ∈ MeasureTheory.discreteSymmInterval 0 N) :
    f x = ∑ j ∈ MeasureTheory.discreteSymmInterval 0 N,
      (∑ y ∈ MeasureTheory.discreteSymmInterval 0 N, f y * neumannEigenfun1D N j y) *
        neumannEigenfun1D N j x :=
  orthonormal_fourier_expand (MeasureTheory.discreteSymmInterval 0 N)
    (fun _ hx' _ hy' ↦ sum_neumannEigenfun1D_mul_dual hx' hy') f hx

/-- One-dimensional Parseval identity for the discrete Neumann eigenbasis on `S_{0,N}`. -/
theorem sum_sq_neumannEigenfun1D_coeff (N : ℕ) (f : ℤ → ℝ) :
    ∑ j ∈ MeasureTheory.discreteSymmInterval 0 N,
      (∑ x ∈ MeasureTheory.discreteSymmInterval 0 N, f x * neumannEigenfun1D N j x) ^ 2 =
      ∑ x ∈ MeasureTheory.discreteSymmInterval 0 N, f x ^ 2 :=
  sum_sq_orthonormal_coeff (MeasureTheory.discreteSymmInterval 0 N)
    (fun _ hx' _ hy' ↦ sum_neumannEigenfun1D_mul_dual hx' hy') f

/-- One-dimensional spectral Dirichlet energy identity on `S_{0,N}`: the eigenvalue-weighted sum
of squared Neumann Fourier coefficients equals `neumannDirichletForm1D N f f`. -/
theorem sum_neumannEigenval1D_mul_coeff_sq (N : ℕ) (f : ℤ → ℝ) :
    ∑ j ∈ (MeasureTheory.discreteSymmInterval 0 N).erase 0,
      neumannEigenval1D N j *
        (∑ x ∈ MeasureTheory.discreteSymmInterval 0 N, f x * neumannEigenfun1D N j x) ^ 2 =
      neumannDirichletForm1D N f f := by
  rw [sum_eigenval_mul_orthonormal_coeff_sq (MeasureTheory.discreteSymmInterval 0 N)
    (MeasureTheory.self_mem_discreteSymmInterval 0 N) (neumannEigenval1D_zero N)
    (fun _ hx' _ hy' ↦ sum_neumannEigenfun1D_mul_dual hx' hy') (sum_mul_neumannLaplacian1D_comm N)
    (fun _ hj _ hx ↦ neumannLaplacian1D_neumannEigenfun1D hj hx) f, sum_mul_neumannLaplacian1D]

/-! ### 3. Multidimensional tensor-product Neumann basis and coordinate drift -/

/-- The `d`-dimensional discrete Neumann (graph) Laplacian on `S_{0,N} = {-N, ..., N}^d`:
`(Δ_{d,N} f)(x) = ∑_{y ∈ S_{0,N}, ‖x - y‖_1 = 1} (f x - f y)`. -/
def neumannLaplacian (d N : ℕ) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  ∑ y ∈ (MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N).filter
    (fun y ↦ PaperLib.DiscreteBox.IsLatticeEdge x y), (f x - f y)

theorem neumannLaplacian_def (d N : ℕ) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    neumannLaplacian d N f x =
      ∑ y ∈ (MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N).filter
        (fun y ↦ PaperLib.DiscreteBox.IsLatticeEdge x y), (f x - f y) := by rfl

/-- Tensor-product discrete Neumann eigenfunction on `S_{0,N} ⊂ ℤ^d` for mode `k : Fin d → ℤ`:
`φ_k(x) = ∏_{r : Fin d} φ_{k_r}(x_r)`. -/
noncomputable def neumannEigenfun (d N : ℕ) (k x : Fin d → ℤ) : ℝ :=
  ∏ r : Fin d, neumannEigenfun1D N (k r) (x r)

theorem neumannEigenfun_def (d N : ℕ) (k x : Fin d → ℤ) :
    neumannEigenfun d N k x = ∏ r : Fin d, neumannEigenfun1D N (k r) (x r) := by rfl

/-- Tensor-product discrete Neumann eigenvalue on `S_{0,N} ⊂ ℤ^d` for mode `k : Fin d → ℤ`:
`λ_k = ∑_{r : Fin d} λ_{k_r}`. -/
noncomputable def neumannEigenval (d N : ℕ) (k : Fin d → ℤ) : ℝ :=
  ∑ r : Fin d, neumannEigenval1D N (k r)

theorem neumannEigenval_def (d N : ℕ) (k : Fin d → ℤ) :
    neumannEigenval d N k = ∑ r : Fin d, neumannEigenval1D N (k r) := by rfl

@[simp, grind =] theorem neumannEigenval_zero (d N : ℕ) : neumannEigenval d N 0 = 0 := by
  simp [neumannEigenval_def]

@[simp, grind =] theorem neumannEigenfun_zero (d N : ℕ) (x : Fin d → ℤ) :
    neumannEigenfun d N 0 x = ((2 * (N : ℝ) + 1) ^ (-(1 : ℝ) / 2)) ^ d := by
  simp [neumannEigenfun_def]

/-- Every `d`-dimensional discrete Neumann eigenvalue is nonnegative. -/
theorem neumannEigenval_nonneg (d N : ℕ) (k : Fin d → ℤ) : 0 ≤ neumannEigenval d N k :=
  Finset.sum_nonneg fun r _ ↦ neumannEigenval1D_nonneg N (k r)

/-- Every `d`-dimensional discrete Neumann eigenvalue is bounded above by `4 d`. -/
theorem neumannEigenval_le_four_mul_dim (d N : ℕ) (k : Fin d → ℤ) :
    neumannEigenval d N k ≤ 4 * (d : ℝ) := by
  rw [neumannEigenval_def]
  exact (Finset.sum_le_sum fun r _ ↦ neumannEigenval1D_le_four N (k r)).trans_eq
    (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm])

/-- Every nonzero mode `k ∈ S_{0,N} \ {0}` on the `d`-dimensional cube has strictly positive
eigenvalue `0 < neumannEigenval d N k`. -/
theorem neumannEigenval_pos {d N : ℕ} {k : Fin d → ℤ}
    (hk : k ∈ MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N) (hk0 : k ≠ 0) :
    0 < neumannEigenval d N k := by
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hk0
  rw [neumannEigenval_def]
  exact Finset.sum_pos' (fun i _ ↦ neumannEigenval1D_nonneg N (k i)) ⟨r, Finset.mem_univ r,
    neumannEigenval1D_pos (Finset.mem_erase.mpr ⟨hr, MeasureTheory.mem_discreteSymmCube.mp hk r⟩)⟩

/-- Single-axis mode evaluation for `neumannEigenval`: `λ_{j e_r} = λ_j`. -/
@[simp, grind =] theorem neumannEigenval_single (d N : ℕ) (r : Fin d) (j : ℤ) :
    neumannEigenval d N (Pi.single r j) = neumannEigenval1D N j := by
  rw [neumannEigenval_def, ← Finset.add_sum_erase Finset.univ
    (fun i : Fin d ↦ neumannEigenval1D N ((Pi.single r j : Fin d → ℤ) i)) (Finset.mem_univ r),
    Pi.single_eq_same, Finset.sum_eq_zero fun i hi ↦ by
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), neumannEigenval1D_zero], add_zero]

/-- Single-axis mode factorization for `neumannEigenfun`:
`φ_{j e_r}(x) = ((2N + 1)^{-1/2})^{d - 1} φ_j(x_r)`. -/
theorem neumannEigenfun_single (d N : ℕ) (r : Fin d) (j : ℤ) (x : Fin d → ℤ) :
    neumannEigenfun d N (Pi.single r j) x =
      ((2 * (N : ℝ) + 1) ^ (-(1 : ℝ) / 2)) ^ (d - 1) * neumannEigenfun1D N j (x r) := by
  rw [neumannEigenfun_def, ← Finset.mul_prod_erase Finset.univ
    (fun i : Fin d ↦ neumannEigenfun1D N ((Pi.single r j : Fin d → ℤ) i) (x i))
    (Finset.mem_univ r), Pi.single_eq_same, Finset.prod_congr rfl fun i hi ↦ show
      neumannEigenfun1D N ((Pi.single r j : Fin d → ℤ) i) (x i) =
        (2 * (N : ℝ) + 1) ^ (-(1 : ℝ) / 2) by
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), neumannEigenfun1D_zero],
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin, mul_comm]

/-- Uniform `L^∞` bound on `d`-dimensional discrete Neumann eigenfunctions:
`|φ_k(x)| ≤ (2 / (2N + 1))^{d / 2}`. -/
theorem abs_neumannEigenfun_le (d N : ℕ) (k x : Fin d → ℤ) :
    |neumannEigenfun d N k x| ≤ (2 / (2 * (N : ℝ) + 1)) ^ ((d : ℝ) / 2) := by
  rw [neumannEigenfun_def, Finset.abs_prod]
  have hc : (0 : ℝ) < 2 / (2 * (N : ℝ) + 1) := by positivity
  refine (prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ abs_nonneg _)
    (fun r _ ↦ abs_neumannEigenfun1D_le N (k r) (x r))).trans_eq ?_
  rw [Finset.prod_const, Finset.card_fin, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hc.le]
  congr 1; ring

/-- Exact orthonormality of the `d`-dimensional tensor-product Neumann eigenfunctions on
`S_{0,N} ⊂ ℤ^d`: `∑_{x ∈ S_{0,N}} φ_k(x) φ_{k'}(x) = δ_{k, k'}`. -/
theorem sum_neumannEigenfun_mul {d N : ℕ} {k k' : Fin d → ℤ}
    (hk : k ∈ MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N)
    (hk' : k' ∈ MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N) :
    ∑ x ∈ MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N,
      neumannEigenfun d N k x * neumannEigenfun d N k' x = if k = k' then 1 else 0 := by
  rw [MeasureTheory.discreteSymmCube_def]
  simp_rw [neumannEigenfun_def, ← Finset.prod_mul_distrib]
  rw [← Finset.prod_univ_sum
    (fun i : Fin d ↦ MeasureTheory.discreteSymmInterval ((0 : Fin d → ℤ) i) N)
    (fun r z ↦ neumannEigenfun1D N (k r) z * neumannEigenfun1D N (k' r) z)]
  simp only [Pi.zero_apply]
  rw [Finset.prod_congr rfl fun r _ ↦ sum_neumannEigenfun1D_mul
    (MeasureTheory.mem_discreteSymmCube.mp hk r) (MeasureTheory.mem_discreteSymmCube.mp hk' r)]
  by_cases hkk' : k = k'
  · subst hkk'; simp
  · simp only [hkk', ↓reduceIte]
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hkk'
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

/-- Dual completeness (resolution of the identity) of `neumannEigenfun` on `S_{0,N} ⊂ ℤ^d`:
`∑_{k ∈ S_{0,N}} φ_k(x) φ_k(y) = δ_{x, y}`. -/
theorem sum_neumannEigenfun_mul_dual {d N : ℕ} {x y : Fin d → ℤ}
    (hx : x ∈ MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N)
    (hy : y ∈ MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N) :
    ∑ k ∈ MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N,
      neumannEigenfun d N k x * neumannEigenfun d N k y = if x = y then 1 else 0 :=
  sum_orthonormal_mul_dual (MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N)
    (fun _ hk _ hk' ↦ sum_neumannEigenfun_mul hk hk') hx hy

/-- Multidimensional discrete Fourier-cosine expansion of `f : (Fin d → ℤ) → ℝ` on `S_{0,N}`. -/
theorem neumannEigenfun_fourier_expand {d N : ℕ} (f : (Fin d → ℤ) → ℝ) {x : Fin d → ℤ}
    (hx : x ∈ MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N) :
    f x = ∑ k ∈ MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N,
      (∑ y ∈ MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N, f y * neumannEigenfun d N k y) *
        neumannEigenfun d N k x :=
  orthonormal_fourier_expand (MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N)
    (fun _ hx' _ hy' ↦ sum_neumannEigenfun_mul_dual hx' hy') f hx

/-- Multidimensional Parseval identity for the tensor-product Neumann eigenbasis on `S_{0,N}`. -/
theorem sum_sq_neumannEigenfun_coeff (d N : ℕ) (f : (Fin d → ℤ) → ℝ) :
    ∑ k ∈ MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N,
      (∑ x ∈ MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N,
        f x * neumannEigenfun d N k x) ^ 2 =
      ∑ x ∈ MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N, f x ^ 2 :=
  sum_sq_orthonormal_coeff (MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N)
    (fun _ hx' _ hy' ↦ sum_neumannEigenfun_mul_dual hx' hy') f

private lemma neumannLaplacian_eq_sum_coord {d N : ℕ} (f : (Fin d → ℤ) → ℝ) {x : Fin d → ℤ}
    (hx : x ∈ MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N) :
    neumannLaplacian d N f x =
      ∑ r : Fin d, neumannLaplacian1D N (fun z ↦ f (Function.update x r z)) (x r) := by
  simp_rw [neumannLaplacian1D_def]
  rw [← Finset.sum_sigma Finset.univ
    (fun r : Fin d ↦ (MeasureTheory.discreteSymmInterval 0 N).filter (fun y ↦ |x r - y| = 1))
    (fun (p : (_ : Fin d) × ℤ) ↦ f (Function.update x p.1 (x p.1)) - f (Function.update x p.1 p.2)),
    neumannLaplacian_def]
  symm
  refine Finset.sum_bij (fun p _ ↦ Function.update x p.1 p.2) ?_ ?_ ?_
    (fun ⟨_, _⟩ _ ↦ by rw [Function.update_eq_self])
  · rintro ⟨r, z⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
    refine Finset.mem_filter.mpr ⟨MeasureTheory.mem_discreteSymmCube.mpr fun i ↦ ?_, ?_⟩
    · by_cases hir : i = r
      · subst hir; simpa using hp.1
      · rw [Function.update_of_ne hir]; exact MeasureTheory.mem_discreteSymmCube.mp hx i
    · rw [PaperLib.DiscreteBox.isLatticeEdge_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
        Function.update_self, Finset.sum_eq_zero fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), sub_self, abs_zero],
        add_zero, hp.2]
  · rintro ⟨r₁, z₁⟩ hp₁ ⟨r₂, z₂⟩ _ heq
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp₁
    obtain rfl : r₁ = r₂ := by
      by_contra hne; have hval := congr_fun heq r₁
      rw [Function.update_self, Function.update_of_ne hne] at hval
      rw [← hval, sub_self, abs_zero] at hp₁; exact absurd hp₁.2 (by norm_num)
    have hz := congr_fun heq r₁; simp only [Function.update_self] at hz
    exact Sigma.ext rfl (heq_of_eq hz)
  · intro y hy; rw [Finset.mem_filter] at hy
    obtain ⟨r, hr⟩ := (PaperLib.DiscreteBox.isLatticeEdge_iff_exists x y).mp hy.2
    refine ⟨⟨r, y r⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨MeasureTheory.mem_discreteSymmCube.mp hy.1 r, by rcases hr with rfl | rfl <;> simp⟩
    · ext i; by_cases hir : i = r
      · subst hir; simp
      · rw [Function.update_of_ne hir]; rcases hr with rfl | rfl <;> simp [Pi.single_eq_of_ne hir]

/-- Exact `d`-dimensional Neumann eigenfunction identity on `S_{0,N} ⊂ ℤ^d`:
`Δ_{d,N} (φ_k)(x) = λ_k φ_k(x)` for `k, x ∈ S_{0,N}`. -/
theorem neumannLaplacian_neumannEigenfun {d N : ℕ} {k x : Fin d → ℤ}
    (hk : k ∈ MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N)
    (hx : x ∈ MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N) :
    neumannLaplacian d N (neumannEigenfun d N k) x =
      neumannEigenval d N k * neumannEigenfun d N k x := by
  rw [neumannLaplacian_eq_sum_coord _ hx, neumannEigenval_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let c : ℝ := ∏ i ∈ Finset.univ.erase r, neumannEigenfun1D N (k i) (x i)
  have hupd : ∀ z : ℤ, neumannEigenfun d N k (Function.update x r z) =
      c * neumannEigenfun1D N (k r) z := fun z ↦ by
    rw [neumannEigenfun_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
      Function.update_self, show ∏ i ∈ Finset.univ.erase r,
        neumannEigenfun1D N (k i) (Function.update x r z i) = c from
        Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)],
      mul_comm]
  simp_rw [hupd]
  rw [show neumannLaplacian1D N (fun z ↦ c * neumannEigenfun1D N (k r) z) (x r) =
      c * neumannLaplacian1D N (neumannEigenfun1D N (k r)) (x r) by
        rw [neumannLaplacian1D_def, neumannLaplacian1D_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    neumannLaplacian1D_neumannEigenfun1D (MeasureTheory.mem_discreteSymmCube.mp hk r)
      (MeasureTheory.mem_discreteSymmCube.mp hx r), ← mul_left_comm,
    show c * neumannEigenfun1D N (k r) (x r) = neumannEigenfun d N k x by
      simpa [Function.update_eq_self] using (hupd (x r)).symm]

private lemma sum_mul_neumannLaplacian_eq_half_edge_sum (d N : ℕ) (f g : (Fin d → ℤ) → ℝ) :
    ∑ x ∈ MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N, f x * neumannLaplacian d N g x =
      (1 / 2 : ℝ) * ∑ x ∈ MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N,
        ∑ y ∈ (MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N).filter
          (PaperLib.DiscreteBox.IsLatticeEdge x), (f x - f y) * (g x - g y) := by
  let C := MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N
  have h1 : ∑ x ∈ C, f x * neumannLaplacian d N g x =
      ∑ x ∈ C, ∑ y ∈ C, if PaperLib.DiscreteBox.IsLatticeEdge x y then f x * (g x - g y) else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [neumannLaplacian_def, Finset.mul_sum, Finset.sum_filter]
  have hsum : 2 * ∑ x ∈ C, f x * neumannLaplacian d N g x =
      ∑ x ∈ C, ∑ y ∈ C.filter (PaperLib.DiscreteBox.IsLatticeEdge x), (f x - f y) * (g x -
        g y) := by
    rw [two_mul, h1, ← Finset.sum_congr rfl fun x _ ↦ (Finset.sum_filter _ _).symm]
    conv_lhs => arg 2; rw [show ∑ x ∈ C, ∑ y ∈ C,
        (if PaperLib.DiscreteBox.IsLatticeEdge x y then f x * (g x - g y) else 0) =
      ∑ x ∈ C, ∑ y ∈ C, if PaperLib.DiscreteBox.IsLatticeEdge x y then f y * (g y - g x) else 0 by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
        simp only [PaperLib.DiscreteBox.isLatticeEdge_symm_iff x y]]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
  linarith

private lemma sum_mul_neumannLaplacian_comm (d N : ℕ) (f g : (Fin d → ℤ) → ℝ) :
    ∑ x ∈ MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N, f x * neumannLaplacian d N g x =
      ∑ x ∈ MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N, neumannLaplacian d N f x * g x := by
  rw [Finset.sum_congr rfl fun x _ ↦ mul_comm (neumannLaplacian d N f x) (g x),
    sum_mul_neumannLaplacian_eq_half_edge_sum, sum_mul_neumannLaplacian_eq_half_edge_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Multidimensional spectral Dirichlet energy identity on `S_{0,N} ⊂ ℤ^d`: eigenvalue-weighted
squared Neumann Fourier coefficients equal half the oriented nearest-neighbor edge energy. -/
theorem sum_neumannEigenval_mul_coeff_sq (d N : ℕ) (f : (Fin d → ℤ) → ℝ) :
    ∑ k ∈ (MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N).erase 0, neumannEigenval d N k *
        (∑ x ∈ MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N,
          f x * neumannEigenfun d N k x) ^ 2 =
      (1 / 2 : ℝ) * ∑ x ∈ MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N,
        ∑ y ∈ (MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N).filter
          (PaperLib.DiscreteBox.IsLatticeEdge x), (f x - f y) ^ 2 := by
  rw [sum_eigenval_mul_orthonormal_coeff_sq (MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N)
    (MeasureTheory.self_mem_discreteSymmCube 0 N) (neumannEigenval_zero d N)
    (fun _ hx' _ hy' ↦ sum_neumannEigenfun_mul_dual hx' hy') (sum_mul_neumannLaplacian_comm d N)
    (fun _ hk _ hx ↦ neumannLaplacian_neumannEigenfun hk hx) f,
    sum_mul_neumannLaplacian_eq_half_edge_sum]; simp_rw [sq]

/-- Coordinate drift Fourier coefficient `α_j` expanding a linear coordinate `x_r` along single-axis
Neumann modes `φ_{j e_r}` on `S_{0,N} ⊂ ℤ^d`:
`0` at `j = 0`, and `((2N + 1)^{-1/2})^{1 - d} ∑_{n = -N}^N n φ_j(n)` for `j ≠ 0`. -/
noncomputable def neumannCoordCoeff (d N : ℕ) (j : ℤ) : ℝ :=
  if j = 0 then 0
  else ((2 * (N : ℝ) + 1) ^ (-(1 : ℝ) / 2)) ^ (1 - (d : ℝ)) *
    ∑ n ∈ MeasureTheory.discreteSymmInterval 0 N, (n : ℝ) * neumannEigenfun1D N j n

theorem neumannCoordCoeff_def (d N : ℕ) (j : ℤ) :
    neumannCoordCoeff d N j =
      if j = 0 then 0
      else ((2 * (N : ℝ) + 1) ^ (-(1 : ℝ) / 2)) ^ (1 - (d : ℝ)) *
        ∑ n ∈ MeasureTheory.discreteSymmInterval 0 N, (n : ℝ) * neumannEigenfun1D N j n := by rfl

@[simp, grind =] theorem neumannCoordCoeff_zero (d N : ℕ) : neumannCoordCoeff d N 0 = 0 := by
  simp [neumannCoordCoeff_def]

private lemma sum_discreteSymmInterval_cast_eq_zero (N : ℕ) :
    ∑ n ∈ MeasureTheory.discreteSymmInterval 0 N, (n : ℝ) = 0 := by
  have hneg : ∑ n ∈ MeasureTheory.discreteSymmInterval 0 N, (n : ℝ) =
      ∑ n ∈ MeasureTheory.discreteSymmInterval 0 N, ((-n : ℤ) : ℝ) := by
    refine Finset.sum_bij (fun n _ ↦ -n) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ by simp)
    · intro n hn; rw [MeasureTheory.mem_discreteSymmInterval] at hn ⊢; omega
    · intro n hn; refine ⟨-n, ?_, by omega⟩; rw [MeasureTheory.mem_discreteSymmInterval] at hn ⊢
      omega
  simp only [Int.cast_neg, Finset.sum_neg_distrib] at hneg; linarith

/-- One-dimensional factorized expansion of a coordinate `x ∈ S_{0,N}` in terms of
`neumannCoordCoeff d N j` and `neumannEigenfun1D N j x` (`1 ≤ d`). -/
theorem coord_eq_phi0_pow_mul_sum_neumannEigenfun1D {d N : ℕ} (hd : 1 ≤ d) {x : ℤ}
    (hx : x ∈ MeasureTheory.discreteSymmInterval 0 N) :
    (x : ℝ) = ((2 * (N : ℝ) + 1) ^ (-(1 : ℝ) / 2)) ^ (d - 1) *
      ∑ j ∈ (MeasureTheory.discreteSymmInterval 0 N).erase 0,
        neumannCoordCoeff d N j * neumannEigenfun1D N j x := by
  let S := MeasureTheory.discreteSymmInterval 0 N
  have hφ₀_pos : 0 < (2 * (N : ℝ) + 1) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hcancel : ((2 * (N : ℝ) + 1) ^ (-(1 : ℝ) / 2)) ^ (d - 1) *
      ((2 * (N : ℝ) + 1) ^ (-(1 : ℝ) / 2)) ^ (1 - (d : ℝ)) = 1 := by
    rw [← Real.rpow_natCast _ (d - 1), Nat.cast_sub hd, ← Real.rpow_add hφ₀_pos]; push_cast
    rw [show (d : ℝ) - 1 + (1 - (d : ℝ)) = 0 by ring, Real.rpow_zero]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j hj ↦ show
      ((2 * (N : ℝ) + 1) ^ (-(1 : ℝ) / 2)) ^ (d - 1) *
          (neumannCoordCoeff d N j * neumannEigenfun1D N j x) =
        (∑ n ∈ S, (n : ℝ) * neumannEigenfun1D N j n) * neumannEigenfun1D N j x by
    simp only [neumannCoordCoeff_def, (Finset.mem_erase.mp hj).1, ↓reduceIte]
    rw [← mul_assoc, ← mul_assoc, hcancel, one_mul]]
  have hzero_term : (∑ n ∈ S, (n : ℝ) * neumannEigenfun1D N 0 n) * neumannEigenfun1D N 0 x = 0 := by
    simp_rw [neumannEigenfun1D_zero]
    rw [← Finset.sum_mul, sum_discreteSymmInterval_cast_eq_zero, zero_mul, zero_mul]
  rw [← add_zero (∑ j ∈ S.erase 0, _), ← hzero_term, add_comm,
    Finset.add_sum_erase S (fun j ↦ (∑ n ∈ S, (n : ℝ) * neumannEigenfun1D N j n) *
      neumannEigenfun1D N j x) (MeasureTheory.self_mem_discreteSymmInterval 0 N),
    ← neumannEigenfun1D_fourier_expand (fun n : ℤ ↦ (n : ℝ)) hx]

/-- Exact expansion of the `r`-th coordinate `(x r : ℝ)` on the `d`-dimensional cube `S_{0,N}`
along single-axis Neumann eigenfunctions `φ_{j e_r}(x)`. -/
theorem coord_eq_sum_neumannCoordCoeff_mul_eigenfun {d N : ℕ} {x : Fin d → ℤ}
    (hx : x ∈ MeasureTheory.discreteSymmCube (0 : Fin d → ℤ) N) (r : Fin d) :
    (x r : ℝ) = ∑ j ∈ (MeasureTheory.discreteSymmInterval 0 N).erase 0,
      neumannCoordCoeff d N j * neumannEigenfun d N (Pi.single r j) x := by
  rw [coord_eq_phi0_pow_mul_sum_neumannEigenfun1D (Nat.one_le_of_lt r.isLt)
    (MeasureTheory.mem_discreteSymmCube.mp hx r), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [neumannEigenfun_single]; ring

/-- Exact spectral Dirichlet sum of the coordinate drift coefficients along axis `r : Fin d`
(`1 ≤ d`): `∑_{j ∈ S_{0,N} \ {0}} α_j^2 λ_{j e_r} = 2 N (2N + 1)^{d - 1}`. -/
theorem sum_neumannCoordCoeff_sq_mul_eigenval {d : ℕ} (hd : 1 ≤ d) (N : ℕ) (r : Fin d) :
    ∑ j ∈ (MeasureTheory.discreteSymmInterval 0 N).erase 0,
      neumannCoordCoeff d N j ^ 2 * neumannEigenval d N (Pi.single r j) =
      2 * (N : ℝ) * (2 * (N : ℝ) + 1) ^ (d - 1) := by
  let S := MeasureTheory.discreteSymmInterval 0 N
  have hL : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have hpow : (((2 * (N : ℝ) + 1) ^ (-(1 : ℝ) / 2)) ^ (1 - (d : ℝ))) ^ 2 =
      (2 * (N : ℝ) + 1) ^ (d - 1) := by
    rw [← Real.rpow_mul hL.le, ← Real.rpow_mul_natCast hL.le,
      show -(1 : ℝ) / 2 * (1 - (d : ℝ)) * (2 : ℕ) = ((d - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub hd]; push_cast; ring, Real.rpow_natCast]
  rw [Finset.sum_congr rfl fun j hj ↦ show
      neumannCoordCoeff d N j ^ 2 * neumannEigenval d N (Pi.single r j) =
        (2 * (N : ℝ) + 1) ^ (d - 1) * (neumannEigenval1D N j *
          (∑ n ∈ S, (n : ℝ) * neumannEigenfun1D N j n) ^ 2) by
    simp only [neumannEigenval_single, neumannCoordCoeff_def, (Finset.mem_erase.mp hj).1,
      ↓reduceIte]
    rw [mul_pow, hpow]; ring,
    ← Finset.mul_sum, sum_neumannEigenval1D_mul_coeff_sq N (fun n : ℤ ↦ (n : ℝ)),
    neumannDirichletForm1D_def]
  simp_rw [show ∀ x : ℤ, (((x + 1 : ℤ) : ℝ) - (x : ℝ)) * (((x + 1 : ℤ) : ℝ) - (x : ℝ)) = 1 from
    fun x ↦ by push_cast; ring]
  rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one,
    show ((N : ℤ) - 1 + 1 - -(N : ℤ)).toNat = 2 * N by omega]; push_cast; ring

/-- Polynomial upper bound on the coordinate drift spectral sum (`1 ≤ d`, `1 ≤ N`):
`∑_{j ∈ S_{0,N} \ {0}} α_j^2 λ_{j e_r} ≤ 2 · 3^{d - 1} N^d`. -/
theorem sum_neumannCoordCoeff_sq_mul_eigenval_le {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) (r : Fin d) :
    ∑ j ∈ (MeasureTheory.discreteSymmInterval 0 N).erase 0,
      neumannCoordCoeff d N j ^ 2 * neumannEigenval d N (Pi.single r j) ≤
      2 * (3 : ℝ) ^ (d - 1) * (N : ℝ) ^ d := by
  rw [sum_neumannCoordCoeff_sq_mul_eigenval hd N r]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 2 * (N : ℝ) + 1 ≤ 3 * (N : ℝ)) (d - 1))
    (by positivity)).trans_eq ?_
  rw [mul_pow, show 2 * (N : ℝ) * ((3 : ℝ) ^ (d - 1) * (N : ℝ) ^ (d - 1)) =
    2 * (3 : ℝ) ^ (d - 1) * ((N : ℝ) * (N : ℝ) ^ (d - 1)) by ring, ← pow_succ',
    Nat.sub_add_cancel hd]

/-! ### 4. Concrete positive and negative benchmark witnesses at `d = 2, N = 1` -/

/-- Positive spectral witness at `d = 2, N = 1`: the nonzero mode `(1, 0) ∈ S_{0,1}^2` has
strictly positive Neumann eigenvalue. -/
theorem neumannEigenval_two_one_pos : 0 < neumannEigenval 2 1 ![1, 0] :=
  neumannEigenval_pos (MeasureTheory.mem_discreteSymmCube.mpr fun i ↦ by fin_cases i <;> simp)
    fun h ↦ by have h0 := congr_fun h 0; simp at h0

/-- Negative (zero-mode) spectral witness at `d = 2, N = 1`: the constant mode `0 ∈ S_{0,1}^2`
lies in the kernel of the Neumann Laplacian (`λ_0 = 0`). -/
theorem neumannEigenval_two_one_zero : neumannEigenval 2 1 0 = 0 := neumannEigenval_zero 2 1

/-- Exact coordinate drift spectral energy benchmark at `d = 2, N = 1`:
`∑_{j ∈ S_{0,1} \ {0}} α_j^2 λ_{j e_0} = 6`. -/
theorem sum_neumannCoordCoeff_sq_mul_eigenval_two_one :
    ∑ j ∈ (MeasureTheory.discreteSymmInterval 0 1).erase 0,
      neumannCoordCoeff 2 1 j ^ 2 * neumannEigenval 2 1 (Pi.single 0 j) = 6 := by
  rw [sum_neumannCoordCoeff_sq_mul_eigenval (by decide : 1 ≤ 2) 1 0]; norm_num

end PaperLib.ProbabilityTheory
