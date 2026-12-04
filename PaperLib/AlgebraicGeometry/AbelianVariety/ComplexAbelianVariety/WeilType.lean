/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexAbelianVariety.Basic
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexAbelianVariety.Polarization
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Complex Abelian Varieties of Weil Type and Weil Hermitian Forms

Foundational theory of complex abelian varieties of Weil type, their associated `K`-valued Weil
Hermitian forms and discriminants in `ℚˣ ⧸ Nm(Kˣ)`, and explicit polarized Weil-type witnesses on
`GaussianPiTorus (2 * n)`, built on
`PaperLib.AlgebraicGeometry.AbelianVariety.ComplexAbelianVariety.{Basic,Polarization}`.
Algebraic Hodge–Weil exterior-power subspaces and Galois descent are developed in
`PaperLib.AlgebraicGeometry.AbelianVariety.ComplexAbelianVariety.HodgeWeil`.

## Main definitions

* `PaperLib.AlgebraicGeometry.IsImaginaryQuadraticGen`, `PaperLib.AlgebraicGeometry.quadNorm`,
  `PaperLib.AlgebraicGeometry.quadNormSubgroup`: imaginary quadratic generator `(d, σ, α)` over
  `ℚ`, norm map, and the norm subgroup `Nm(Kˣ) ≤ ℚˣ`.
* `PaperLib.AlgebraicGeometry.weilHermitianForm`,
  `PaperLib.AlgebraicGeometry.weilHermitianGramMatrix`,
  `PaperLib.AlgebraicGeometry.weilHermitianDiscriminantOfBasis`,
  `PaperLib.AlgebraicGeometry.weilHermitianDiscriminant`: `K`-valued Weil Hermitian form
  `H(x, y) = E(η(α) x, y) + α E(x, y)`, Gram matrix, and discriminant in
  `ℚˣ ⧸ quadNormSubgroup σ`.
* `PaperLib.AlgebraicGeometry.ratAnalyticRep`, `PaperLib.AlgebraicGeometry.IsWeilType`,
  `PaperLib.AlgebraicGeometry.IsPolarizedWeilType`: rational analytic representation on
  `ℚ ⊗[ℤ] ComplexTorusEnd Γ`, complex abelian varieties of Weil type, and polarized Weil-type
  structures.
* `PaperLib.AlgebraicGeometry.gaussianPiWeilAlgHom`: explicit `ℚ`-algebra homomorphism from
  `QuadraticAlgebra ℚ (-1) 0` into `ℚ ⊗[ℤ] ComplexTorusEnd (gaussianPiLattice (2 * n))`.

## Main results

* `PaperLib.AlgebraicGeometry.not_isSquare_neg_of_pos`,
  `PaperLib.AlgebraicGeometry.isField_quadraticAlgebra_neg_of_pos`,
  `PaperLib.AlgebraicGeometry.isImaginaryQuadraticGen_quadraticAlgebra`: field realization of
  `IsImaginaryQuadraticGen d` on `QuadraticAlgebra ℚ (-d) 0`.
* `PaperLib.AlgebraicGeometry.weilHermitianForm_smul_left`,
  `PaperLib.AlgebraicGeometry.weilHermitianForm_smul_right`,
  `PaperLib.AlgebraicGeometry.weilHermitianForm_conj_symm`,
  `PaperLib.AlgebraicGeometry.weilHermitianForm_nondegenerate_iff`,
  `PaperLib.AlgebraicGeometry.weilHermitianDiscriminant_eq_of_basis`: sesquilinearity,
  nondegeneracy, and basis invariance of the Weil Hermitian discriminant.
* `PaperLib.AlgebraicGeometry.IsPolarizedWeilType.hermitian_norm_scaling`: norm scaling of the
  polarization Hermitian form under `K`.
* `PaperLib.AlgebraicGeometry.isPolarizedWeilType_gaussianPi`,
  `PaperLib.AlgebraicGeometry.isPolarizedWeilType_gaussianPi_fourfold`: explicit polarized
  Weil-type witnesses on `GaussianPiTorus (2 * n)` (including the fourfold `n = 2`).

## References

Standalone complex-abelian-variety Weil-type foundation for `PaperLib`, paired 1-to-1
(`sec:wt-weil-type`, `subsec:wt-imag-quad`, `def:wt-imag-quad-gen`, `thm:wt-quad-alg-gen`,
`def:wt-quad-norm`, `def:wt-quad-norm-subgroup`, `subsec:wt-weil-hermitian`,
`def:wt-weil-hermitian`, `thm:wt-weil-hermitian-sesqui`, `thm:wt-weil-hermitian-nondeg`,
`def:wt-gram-matrix`, `thm:wt-gram-det-rat`, `thm:wt-gram-change-basis`, `def:wt-discriminant`,
`thm:wt-discriminant-invariance`, `subsec:wt-weil-type-def`, `def:wt-rat-analytic-rep`,
`lem:wt-rat-analytic-rep-tmul`, `lem:wt-rat-analytic-rep-algebra-map`,
`def:wt-is-weil-type`, `def:wt-is-polarized-weil-type`, `thm:wt-hermitian-norm-scaling`,
`subsec:wt-gaussian-witness`, `def:wt-gaussian-weil-hom`, `thm:wt-gaussian-polarized-weil`,
`cor:wt-gaussian-fourfold`); see:
* A. Weil, *Abelian varieties and the Hodge ring*, Collected Papers, Vol. III, Springer, 1980,
  pp. 421–429.
* B. van Geemen, *An introduction to the Hodge conjecture for abelian varieties*, in *Algebraic
  Cycles and Hodge Theory*, Lecture Notes in Math. 1594, Springer, 1994, pp. 233–252.
-/

public section

open Function Set
open scoped TensorProduct Matrix

namespace PaperLib.AlgebraicGeometry

noncomputable section

/-! ### Part 1: Imaginary quadratic involution and norm subgroup -/

section ImaginaryQuadratic

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- Predicate characterizing an imaginary quadratic extension `K / ℚ` equipped with its
nontrivial `ℚ`-algebra involution `σ` and a generator `α ∈ K` satisfying `α ^ 2 = -d` (`d > 0`),
`σ α = -α`, and fixed field `ℚ`. -/
def IsImaginaryQuadraticGen (d : ℚ) (σ : K ≃ₐ[ℚ] K) (α : K) : Prop :=
  0 < d ∧ σ.trans σ = AlgEquiv.refl ∧ α ^ 2 = algebraMap ℚ K (-d) ∧ σ α = -α ∧
    ∀ x : K, σ x = x → ∃ q : ℚ, x = algebraMap ℚ K q

theorem isImaginaryQuadraticGen_def (d : ℚ) (σ : K ≃ₐ[ℚ] K) (α : K) :
    IsImaginaryQuadraticGen d σ α =
      (0 < d ∧ σ.trans σ = AlgEquiv.refl ∧ α ^ 2 = algebraMap ℚ K (-d) ∧ σ α = -α ∧
        ∀ x : K, σ x = x → ∃ q : ℚ, x = algebraMap ℚ K q) := by rfl

@[grind =] theorem isImaginaryQuadraticGen_iff {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K} :
    IsImaginaryQuadraticGen d σ α ↔
      0 < d ∧ σ.trans σ = AlgEquiv.refl ∧ α ^ 2 = algebraMap ℚ K (-d) ∧ σ α = -α ∧
        ∀ x : K, σ x = x → ∃ q : ℚ, x = algebraMap ℚ K q := by rfl

/-- Positivity of the discriminant parameter `d`. -/
theorem IsImaginaryQuadraticGen.pos {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (h : IsImaginaryQuadraticGen d σ α) : 0 < d := h.1

/-- The involution `σ` satisfies `σ (σ x) = x` for all `x : K`. -/
theorem IsImaginaryQuadraticGen.involutive {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (h : IsImaginaryQuadraticGen d σ α) (x : K) : σ (σ x) = x :=
  AlgEquiv.congr_fun h.2.1 x

/-- Defining square relation `α ^ 2 = algebraMap ℚ K (-d)`. -/
theorem IsImaginaryQuadraticGen.sq {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (h : IsImaginaryQuadraticGen d σ α) : α ^ 2 = algebraMap ℚ K (-d) := h.2.2.1

/-- Sign reversal `σ α = -α`. -/
theorem IsImaginaryQuadraticGen.map_gen {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (h : IsImaginaryQuadraticGen d σ α) : σ α = -α := h.2.2.2.1

/-- Every `σ`-fixed element of `K` lies in the image of `algebraMap ℚ K`. -/
theorem IsImaginaryQuadraticGen.fixed_eq_algebraMap {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (h : IsImaginaryQuadraticGen d σ α) {x : K} (hx : σ x = x) :
    ∃ q : ℚ, x = algebraMap ℚ K q := h.2.2.2.2 x hx

/-- For a positive rational `d`, `-d` is not a square in `ℚ`. -/
theorem not_isSquare_neg_of_pos {d : ℚ} (hd : 0 < d) : ¬ IsSquare (-d) := by
  rintro ⟨r, hr⟩
  nlinarith [sq_nonneg r]

/-- For a positive rational `d`, `QuadraticAlgebra ℚ (-d) 0` is a field. -/
theorem isField_quadraticAlgebra_neg_of_pos {d : ℚ} (hd : 0 < d) :
    IsField (QuadraticAlgebra ℚ (-d) 0) := by
  have : Fact (¬ IsSquare (-d)) := ⟨not_isSquare_neg_of_pos hd⟩
  exact Field.toIsField (QuadraticAlgebra ℚ (-d) 0)

/-- `QuadraticAlgebra ℚ (-d) 0` with `QuadraticAlgebra.starAlgEquiv` and `QuadraticAlgebra.omega`
satisfies `IsImaginaryQuadraticGen d` whenever `0 < d`. -/
theorem isImaginaryQuadraticGen_quadraticAlgebra {d : ℚ} (hd : 0 < d) :
    IsImaginaryQuadraticGen d
      (QuadraticAlgebra.starAlgEquiv (R := ℚ) (a := -d) (b := 0))
      QuadraticAlgebra.omega := by
  refine ⟨hd, ?_, ?_, ?_, ?_⟩
  · ext x <;> simp [QuadraticAlgebra.starAlgEquiv_apply]
  · simp [QuadraticAlgebra.omega_pow_two_eq_add, Algebra.algebraMap_eq_smul_one]
  · rw [QuadraticAlgebra.starAlgEquiv_apply]
    ext <;> simp [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  · intro x hx
    rw [QuadraticAlgebra.starAlgEquiv_apply] at hx
    have him : -x.im = x.im := by
      have h1 := congrArg QuadraticAlgebra.im hx
      simpa [QuadraticAlgebra.im_star] using h1
    have hx0 : x.im = 0 := by linarith
    refine ⟨x.re, ?_⟩
    ext <;> simp [hx0]

/-- The quadratic norm `Nm(x) = x * σ x` associated to an algebra involution `σ : K ≃ₐ[ℚ] K`. -/
def quadNorm (σ : K ≃ₐ[ℚ] K) (x : K) : K := x * σ x

theorem quadNorm_def (σ : K ≃ₐ[ℚ] K) : quadNorm σ = fun x ↦ x * σ x := by rfl

@[simp, grind =] theorem quadNorm_apply (σ : K ≃ₐ[ℚ] K) (x : K) :
    quadNorm σ x = x * σ x := by rfl

/-- The multiplicative norm subgroup `Nm(Kˣ) ∩ ℚˣ ≤ ℚˣ` associated to `σ : K ≃ₐ[ℚ] K`. -/
def quadNormSubgroup (σ : K ≃ₐ[ℚ] K) : Subgroup ℚˣ where
  carrier := {u : ℚˣ | ∃ x : Kˣ, algebraMap ℚ K (u : ℚ) = (x : K) * σ x}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro u v ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨x * y, ?_⟩
    simp only [Units.val_mul, map_mul, hx, hy]
    ring
  inv_mem' := by
    rintro u ⟨x, hx⟩
    refine ⟨x⁻¹, ?_⟩
    have hmul : algebraMap ℚ K ((u⁻¹ : ℚˣ) : ℚ) * ((x : K) * σ x) = 1 := by
      rw [← hx, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    have hinv : ((x⁻¹ : Kˣ) : K) * σ (x⁻¹ : Kˣ) * ((x : K) * σ x) = 1 := by
      calc ((x⁻¹ : Kˣ) : K) * σ (x⁻¹ : Kˣ) * ((x : K) * σ x)
          = (((x⁻¹ : Kˣ) : K) * (x : K)) * (σ (x⁻¹ : Kˣ) * σ x) := by ring
        _ = 1 * σ (((x⁻¹ : Kˣ) : K) * (x : K)) := by
          rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
        _ = 1 := by simp
    calc algebraMap ℚ K ((u⁻¹ : ℚˣ) : ℚ)
        = algebraMap ℚ K ((u⁻¹ : ℚˣ) : ℚ) *
            (((x : K) * σ x) * (((x⁻¹ : Kˣ) : K) * σ (x⁻¹ : Kˣ))) := by
          rw [mul_comm ((x : K) * σ x), hinv, mul_one]
      _ = (algebraMap ℚ K ((u⁻¹ : ℚˣ) : ℚ) * ((x : K) * σ x)) *
            (((x⁻¹ : Kˣ) : K) * σ (x⁻¹ : Kˣ)) := by ring
      _ = ((x⁻¹ : Kˣ) : K) * σ (x⁻¹ : Kˣ) := by rw [hmul, one_mul]

theorem quadNormSubgroup_def (σ : K ≃ₐ[ℚ] K) :
    (quadNormSubgroup σ : Set ℚˣ) =
      {u : ℚˣ | ∃ x : Kˣ, algebraMap ℚ K (u : ℚ) = (x : K) * σ x} := by rfl

@[grind =] theorem mem_quadNormSubgroup_iff {σ : K ≃ₐ[ℚ] K} {u : ℚˣ} :
    u ∈ quadNormSubgroup σ ↔ ∃ x : Kˣ, algebraMap ℚ K (u : ℚ) = (x : K) * σ x := by rfl

end ImaginaryQuadratic

section ImaginaryQuadraticField

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- In a field `K` with `IsImaginaryQuadraticGen d σ α`, the generator `α` is nonzero. -/
theorem IsImaginaryQuadraticGen.gen_ne_zero {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (h : IsImaginaryQuadraticGen d σ α) : α ≠ 0 := by
  intro h0
  have hsq := h.sq
  rw [h0, zero_pow (by decide : 2 ≠ 0)] at hsq
  have hd0 : (-d : ℚ) = 0 := (algebraMap ℚ K).injective (by simpa using hsq.symm)
  linarith [h.pos]

/-- Every element of `K` decomposes as `a + b * α` with `a, b ∈ ℚ`. -/
theorem IsImaginaryQuadraticGen.exists_rat_decomp {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (h : IsImaginaryQuadraticGen d σ α) (x : K) :
    ∃ a b : ℚ, x = algebraMap ℚ K a + algebraMap ℚ K b * α := by
  have h2 : (2 : K) ≠ 0 := fun h0 ↦ by
    have hq : (2 : ℚ) = 0 := (algebraMap ℚ K).injective (by simpa using h0)
    norm_num at hq
  have hu : σ ((x + σ x) / 2) = (x + σ x) / 2 := by
    rw [map_div₀, map_add, h.involutive, map_ofNat, add_comm]
  have hv : σ ((x - σ x) / (2 * α)) = (x - σ x) / (2 * α) := by
    rw [map_div₀, map_sub, h.involutive, map_mul, map_ofNat, h.map_gen]
    field_simp [h2, h.gen_ne_zero]
    ring
  obtain ⟨a, ha⟩ := h.fixed_eq_algebraMap hu
  obtain ⟨b, hb⟩ := h.fixed_eq_algebraMap hv
  refine ⟨a, b, ?_⟩
  rw [← ha, ← hb]
  field_simp [h2, h.gen_ne_zero]
  ring

/-- Linear independence of `1` and `α` over `ℚ`: `a + b * α = 0` implies `a = 0` and `b = 0`. -/
theorem IsImaginaryQuadraticGen.rat_linear_indep {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (h : IsImaginaryQuadraticGen d σ α) {a b : ℚ}
    (hab : algebraMap ℚ K a + algebraMap ℚ K b * α = 0) : a = 0 ∧ b = 0 := by
  have h2 : (2 : K) ≠ 0 := fun h0 ↦ by
    have hq : (2 : ℚ) = 0 := (algebraMap ℚ K).injective (by simpa using h0)
    norm_num at hq
  have hσ := congrArg σ hab
  simp only [map_add, map_mul, map_zero, AlgEquiv.commutes, h.map_gen, mul_neg] at hσ
  have haK : (2 : K) * algebraMap ℚ K a = 0 := by linear_combination hab + hσ
  have hbK : (2 : K) * (algebraMap ℚ K b * α) = 0 := by linear_combination hab - hσ
  have ha0 : algebraMap ℚ K a = 0 := (mul_eq_zero.mp haK).resolve_left h2
  have hb0 : algebraMap ℚ K b = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hbK).resolve_left h2)).resolve_right h.gen_ne_zero
  exact ⟨(algebraMap ℚ K).injective (by simpa using ha0),
    (algebraMap ℚ K).injective (by simpa using hb0)⟩

end ImaginaryQuadraticField

/-! ### Part 2: Weil Hermitian form, Gram matrix, and discriminant -/

section WeilHermitian

variable {K U : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup U] [Module ℚ U]

/-- Equivalence between skew-symmetry `E (η α x) y = -E x (η α y)` and norm-scaling
`E (η α x) (η α y) = d * E x y` when `α ^ 2 = -d` with `d ≠ 0`. -/
theorem isSkew_iff_apply_apply_eq_smul {d : ℚ} (hd : d ≠ 0)
    (η : K →ₐ[ℚ] Module.End ℚ U) {α : K} (hα : α ^ 2 = algebraMap ℚ K (-d))
    (E : LinearMap.BilinForm ℚ U) :
    (∀ x y : U, E (η α x) y = -E x (η α y)) ↔
      (∀ x y : U, E (η α x) (η α y) = d * E x y) := by
  have hsq : ∀ z : U, η α (η α z) = (-d) • z := fun z ↦ by
    have h1 : η α (η α z) = (η α * η α) z := rfl
    rw [h1, ← map_mul, ← sq, hα, AlgHom.commutes]
    rfl
  constructor
  · intro hskew x y
    rw [hskew x (η α y), hsq y, map_smul, smul_eq_mul]
    ring
  · intro hmul x y
    have h1 := hmul x (η α y)
    rw [hsq y, map_smul, smul_eq_mul] at h1
    have h2 : d * (E (η α x) y + E x (η α y)) = 0 := by linarith
    have h3 : E (η α x) y + E x (η α y) = 0 := (mul_eq_zero.mp h2).resolve_left hd
    linarith

/-- The `K`-valued **Weil Hermitian form** `H(x, y) = E(η(α) x, y) + α * E(x, y)` associated to
an alternating `ℚ`-bilinear form `E` and an action `η : K →ₐ[ℚ] Module.End ℚ U`. -/
def weilHermitianForm (η : K →ₐ[ℚ] Module.End ℚ U) (α : K)
    (E : LinearMap.BilinForm ℚ U) (x y : U) : K :=
  algebraMap ℚ K (E (η α x) y) + α * algebraMap ℚ K (E x y)

theorem weilHermitianForm_def (η : K →ₐ[ℚ] Module.End ℚ U) (α : K)
    (E : LinearMap.BilinForm ℚ U) :
    weilHermitianForm η α E =
      fun x y ↦ algebraMap ℚ K (E (η α x) y) + α * algebraMap ℚ K (E x y) := by rfl

@[simp, grind =] theorem weilHermitianForm_apply (η : K →ₐ[ℚ] Module.End ℚ U) (α : K)
    (E : LinearMap.BilinForm ℚ U) (x y : U) :
    weilHermitianForm η α E x y =
      algebraMap ℚ K (E (η α x) y) + α * algebraMap ℚ K (E x y) := by rfl

/-- Additivity of `weilHermitianForm` in the first argument. -/
theorem weilHermitianForm_add_left (η : K →ₐ[ℚ] Module.End ℚ U) (α : K)
    (E : LinearMap.BilinForm ℚ U) (x₁ x₂ y : U) :
    weilHermitianForm η α E (x₁ + x₂) y =
      weilHermitianForm η α E x₁ y + weilHermitianForm η α E x₂ y := by
  simp only [weilHermitianForm_apply, map_add, LinearMap.add_apply]
  ring

/-- Additivity of `weilHermitianForm` in the second argument. -/
theorem weilHermitianForm_add_right (η : K →ₐ[ℚ] Module.End ℚ U) (α : K)
    (E : LinearMap.BilinForm ℚ U) (x y₁ y₂ : U) :
    weilHermitianForm η α E x (y₁ + y₂) =
      weilHermitianForm η α E x y₁ + weilHermitianForm η α E x y₂ := by
  simp only [weilHermitianForm_apply, map_add]
  ring

/-- `weilHermitianForm` vanishes when the first argument is `0`. -/
theorem weilHermitianForm_zero_left (η : K →ₐ[ℚ] Module.End ℚ U) (α : K)
    (E : LinearMap.BilinForm ℚ U) (y : U) :
    weilHermitianForm η α E 0 y = 0 := by simp

/-- `weilHermitianForm` vanishes when the second argument is `0`. -/
theorem weilHermitianForm_zero_right (η : K →ₐ[ℚ] Module.End ℚ U) (α : K)
    (E : LinearMap.BilinForm ℚ U) (x : U) :
    weilHermitianForm η α E x 0 = 0 := by simp

/-- Finite-sum linearity of `weilHermitianForm` in the first argument. -/
theorem weilHermitianForm_sum_left {ι : Type*} (s : Finset ι)
    (η : K →ₐ[ℚ] Module.End ℚ U) (α : K) (E : LinearMap.BilinForm ℚ U)
    (f : ι → U) (y : U) :
    weilHermitianForm η α E (∑ i ∈ s, f i) y = ∑ i ∈ s, weilHermitianForm η α E (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, weilHermitianForm_add_left, ih, Finset.sum_insert ha]

/-- Finite-sum linearity of `weilHermitianForm` in the second argument. -/
theorem weilHermitianForm_sum_right {ι : Type*} (s : Finset ι)
    (η : K →ₐ[ℚ] Module.End ℚ U) (α : K) (E : LinearMap.BilinForm ℚ U)
    (x : U) (f : ι → U) :
    weilHermitianForm η α E x (∑ i ∈ s, f i) = ∑ i ∈ s, weilHermitianForm η α E x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, weilHermitianForm_add_right, ih, Finset.sum_insert ha]

/-- The `Module K U` structure induced by an algebra homomorphism `η : K →ₐ[ℚ] Module.End ℚ U`. -/
@[expose, instance_reducible]
def moduleOfAlgHom (η : K →ₐ[ℚ] Module.End ℚ U) : Module K U :=
  Module.compHom U η.toRingHom

/-- The Gram matrix `(H(b i, b j))_{i,j}` of `weilHermitianForm` in a `K`-basis `b`. -/
def weilHermitianGramMatrix {ι : Type*} [Module K U]
    (η : K →ₐ[ℚ] Module.End ℚ U) (α : K) (E : LinearMap.BilinForm ℚ U)
    (b : Module.Basis ι K U) : Matrix ι ι K :=
  Matrix.of fun i j ↦ weilHermitianForm η α E (b i) (b j)

theorem weilHermitianGramMatrix_def {ι : Type*} [Module K U]
    (η : K →ₐ[ℚ] Module.End ℚ U) (α : K) (E : LinearMap.BilinForm ℚ U)
    (b : Module.Basis ι K U) :
    weilHermitianGramMatrix η α E b =
      Matrix.of fun i j ↦ weilHermitianForm η α E (b i) (b j) := by rfl

@[simp, grind =] theorem weilHermitianGramMatrix_apply {ι : Type*} [Module K U]
    (η : K →ₐ[ℚ] Module.End ℚ U) (α : K) (E : LinearMap.BilinForm ℚ U)
    (b : Module.Basis ι K U) (i j : ι) :
    weilHermitianGramMatrix η α E b i j = weilHermitianForm η α E (b i) (b j) := by rfl

end WeilHermitian

section WeilHermitianField

variable {K U : Type*} [Field K] [Algebra ℚ K] [AddCommGroup U] [Module ℚ U]

private lemma weilHermitianForm_rat_smul_left (η : K →ₐ[ℚ] Module.End ℚ U) (α : K)
    (E : LinearMap.BilinForm ℚ U) (q : ℚ) (x y : U) :
    weilHermitianForm η α E (η (algebraMap ℚ K q) x) y =
      algebraMap ℚ K q * weilHermitianForm η α E x y := by
  have h1 : η (algebraMap ℚ K q) x = q • x := by
    rw [AlgHom.commutes]; rfl
  simp only [weilHermitianForm_apply, h1, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul]
  ring

private lemma weilHermitianForm_rat_smul_right (η : K →ₐ[ℚ] Module.End ℚ U) (α : K)
    (E : LinearMap.BilinForm ℚ U) (q : ℚ) (x y : U) :
    weilHermitianForm η α E x (η (algebraMap ℚ K q) y) =
      algebraMap ℚ K q * weilHermitianForm η α E x y := by
  have h1 : η (algebraMap ℚ K q) y = q • y := by
    rw [AlgHom.commutes]; rfl
  simp only [weilHermitianForm_apply, h1, map_smul, smul_eq_mul, map_mul]
  ring

private lemma weilHermitianForm_alpha_left {d : ℚ} (η : K →ₐ[ℚ] Module.End ℚ U) {α : K}
    (hα : α ^ 2 = algebraMap ℚ K (-d)) (E : LinearMap.BilinForm ℚ U) (x y : U) :
    weilHermitianForm η α E (η α x) y = α * weilHermitianForm η α E x y := by
  have hsq : η α (η α x) = (-d) • x := by
    change (η α * η α) x = (-d) • x
    rw [← map_mul, ← sq, hα, AlgHom.commutes]; rfl
  rw [weilHermitianForm_apply, hsq, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul,
    ← hα, weilHermitianForm_apply]
  ring

private lemma weilHermitianForm_alpha_right {d : ℚ} (η : K →ₐ[ℚ] Module.End ℚ U) {α : K}
    (hα : α ^ 2 = algebraMap ℚ K (-d)) (E : LinearMap.BilinForm ℚ U)
    (hskew : ∀ x y : U, E (η α x) y = -E x (η α y)) (x y : U) :
    weilHermitianForm η α E x (η α y) = (-α) * weilHermitianForm η α E x y := by
  have hsq : η α (η α y) = (-d) • y := by
    change (η α * η α) y = (-d) • y
    rw [← map_mul, ← sq, hα, AlgHom.commutes]; rfl
  have hmul : E (η α x) (η α y) = d * E x y := by
    rw [hskew x (η α y), hsq, map_smul, smul_eq_mul]; ring
  have hneg : E x (η α y) = -E (η α x) y := by linarith [hskew x y]
  rw [weilHermitianForm_apply, hmul, hneg, map_mul, map_neg, weilHermitianForm_apply]
  have hd : algebraMap ℚ K d = -(α ^ 2) := by rw [hα, map_neg, neg_neg]
  rw [hd]
  ring

/-- `K`-linearity of `weilHermitianForm` in the first argument: `H(η k x, y) = k * H(x, y)`. -/
theorem weilHermitianForm_smul_left {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (η : K →ₐ[ℚ] Module.End ℚ U)
    (E : LinearMap.BilinForm ℚ U) (k : K) (x y : U) :
    weilHermitianForm η α E (η k x) y = k * weilHermitianForm η α E x y := by
  obtain ⟨a, b, rfl⟩ := hgen.exists_rat_decomp k
  simp only [map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp,
    weilHermitianForm_add_left, weilHermitianForm_rat_smul_left,
    weilHermitianForm_alpha_left η hgen.sq]
  ring

/-- `σ`-antilinearity of `weilHermitianForm` in the second argument:
`H(x, η k y) = σ k * H(x, y)`. -/
theorem weilHermitianForm_smul_right {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (η : K →ₐ[ℚ] Module.End ℚ U)
    (E : LinearMap.BilinForm ℚ U) (hskew : ∀ x y : U, E (η α x) y = -E x (η α y))
    (k : K) (x y : U) :
    weilHermitianForm η α E x (η k y) = σ k * weilHermitianForm η α E x y := by
  obtain ⟨a, b, rfl⟩ := hgen.exists_rat_decomp k
  simp only [map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp, AlgEquiv.commutes,
    hgen.map_gen, weilHermitianForm_add_right, weilHermitianForm_rat_smul_right,
    weilHermitianForm_alpha_right η hgen.sq E hskew]
  ring

/-- Conjugate symmetry `σ (H y x) = H x y` of the Weil Hermitian form. -/
theorem weilHermitianForm_conj_symm {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (η : K →ₐ[ℚ] Module.End ℚ U)
    {E : LinearMap.BilinForm ℚ U} (hE : E.IsAlt)
    (hskew : ∀ x y : U, E (η α x) y = -E x (η α y)) (x y : U) :
    σ (weilHermitianForm η α E y x) = weilHermitianForm η α E x y := by
  simp only [weilHermitianForm_apply, map_add, map_mul, AlgEquiv.commutes, hgen.map_gen]
  have h1 : E (η α y) x = E (η α x) y := by
    have hneg := hE.neg_eq (η α y) x
    have hs := hskew x y
    linear_combination -hneg - hs
  have h2 : E y x = -E x y := by linear_combination -(hE.neg_eq y x)
  rw [h1, h2, map_neg]
  ring

/-- `H x y = 0` for all `y` iff `E x y = 0` for all `y`. -/
theorem weilHermitianForm_forall_eq_zero_iff {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (η : K →ₐ[ℚ] Module.End ℚ U)
    (E : LinearMap.BilinForm ℚ U) (hskew : ∀ x y : U, E (η α x) y = -E x (η α y)) (x : U) :
    (∀ y : U, weilHermitianForm η α E x y = 0) ↔ ∀ y : U, E x y = 0 := by
  constructor
  · intro hH y
    have h0 := hH y
    rw [weilHermitianForm_apply, mul_comm α] at h0
    exact (hgen.rat_linear_indep h0).2
  · intro hE y
    rw [weilHermitianForm_apply, hskew x y, hE (η α y), hE y]
    simp

/-- Nondegeneracy of the Weil Hermitian form `H` is equivalent to nondegeneracy of `E`. -/
theorem weilHermitianForm_nondegenerate_iff {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (η : K →ₐ[ℚ] Module.End ℚ U)
    {E : LinearMap.BilinForm ℚ U} (hE : E.IsAlt)
    (hskew : ∀ x y : U, E (η α x) y = -E x (η α y)) :
    (∀ x : U, (∀ y : U, weilHermitianForm η α E x y = 0) → x = 0) ↔ E.Nondegenerate := by
  rw [show E.Nondegenerate ↔ ∀ x : U, (∀ y : U, E x y = 0) → x = 0 from
    LinearMap.IsRefl.nondegenerate_iff_separatingLeft hE.isRefl]
  constructor <;> intro h x hx
  · exact h x ((weilHermitianForm_forall_eq_zero_iff hgen η E hskew x).mpr hx)
  · exact h x ((weilHermitianForm_forall_eq_zero_iff hgen η E hskew x).mp hx)

/-- The determinant of the Weil Hermitian Gram matrix is fixed by `σ`. -/
theorem map_det_weilHermitianGramMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Module K U] {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (η : K →ₐ[ℚ] Module.End ℚ U)
    {E : LinearMap.BilinForm ℚ U} (hE : E.IsAlt)
    (hskew : ∀ x y : U, E (η α x) y = -E x (η α y)) (b : Module.Basis ι K U) :
    σ (weilHermitianGramMatrix η α E b).det = (weilHermitianGramMatrix η α E b).det := by
  change σ.toRingHom (weilHermitianGramMatrix η α E b).det = _
  rw [RingHom.map_det σ.toRingHom (weilHermitianGramMatrix η α E b)]
  have hmap : σ.toRingHom.mapMatrix (weilHermitianGramMatrix η α E b) =
      (weilHermitianGramMatrix η α E b)ᵀ := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.transpose_apply,
      weilHermitianGramMatrix_apply]
    exact weilHermitianForm_conj_symm hgen η hE hskew (b j) (b i)
  rw [hmap, Matrix.det_transpose]

/-- The determinant of the Weil Hermitian Gram matrix is a rational number in `K`. -/
theorem exists_rat_eq_det_weilHermitianGramMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Module K U] {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (η : K →ₐ[ℚ] Module.End ℚ U)
    {E : LinearMap.BilinForm ℚ U} (hE : E.IsAlt)
    (hskew : ∀ x y : U, E (η α x) y = -E x (η α y)) (b : Module.Basis ι K U) :
    ∃ q : ℚ, algebraMap ℚ K q = (weilHermitianGramMatrix η α E b).det := by
  obtain ⟨q, hq⟩ := hgen.fixed_eq_algebraMap
    (map_det_weilHermitianGramMatrix hgen η hE hskew b)
  exact ⟨q, hq.symm⟩

/-- Nondegeneracy of `E` implies nonvanishing of the Weil Hermitian Gram determinant. -/
theorem det_weilHermitianGramMatrix_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Module K U] {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (η : K →ₐ[ℚ] Module.End ℚ U)
    (hη : ∀ (k : K) (x : U), η k x = k • x)
    {E : LinearMap.BilinForm ℚ U} (hE : E.IsAlt)
    (hskew : ∀ x y : U, E (η α x) y = -E x (η α y))
    (hnd : E.Nondegenerate) (b : Module.Basis ι K U) :
    (weilHermitianGramMatrix η α E b).det ≠ 0 := by
  intro hdet
  have hdetT : (weilHermitianGramMatrix η α E b)ᵀ.det = 0 := by rwa [Matrix.det_transpose]
  obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  let x : U := ∑ i : ι, v i • b i
  have hx_ne : x ≠ 0 := by
    intro hx0
    apply hv_ne
    ext i
    have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent v hx0 i
    simpa using hlin
  have hH0 : ∀ y : U, weilHermitianForm η α E x y = 0 := by
    intro y
    rw [← b.sum_repr y, weilHermitianForm_sum_right]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← hη (b.repr y j) (b j), weilHermitianForm_smul_right hgen η E hskew]
    have hxj : weilHermitianForm η α E x (b j) = 0 := by
      dsimp only [x]
      rw [weilHermitianForm_sum_left]
      have hterm : ∑ i : ι, weilHermitianForm η α E (v i • b i) (b j) =
          ((weilHermitianGramMatrix η α E b)ᵀ.mulVec v) j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          weilHermitianGramMatrix_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hη (v i) (b i), weilHermitianForm_smul_left hgen η E, mul_comm]
      rw [hterm, hv, Pi.zero_apply]
    rw [hxj, mul_zero]
  exact hx_ne ((weilHermitianForm_nondegenerate_iff hgen η hE hskew).mpr hnd x hH0)

/-- Change-of-basis matrix identity for the Weil Hermitian Gram matrix:
`M₂ = P * M₁ * (P.map σ)ᵀ` where `P = (b₁.toMatrix b₂)ᵀ`. -/
theorem weilHermitianGramMatrix_change_basis {ι : Type*} [Fintype ι]
    [Module K U] {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (η : K →ₐ[ℚ] Module.End ℚ U)
    (hη : ∀ (k : K) (x : U), η k x = k • x)
    (E : LinearMap.BilinForm ℚ U) (hskew : ∀ x y : U, E (η α x) y = -E x (η α y))
    (b₁ b₂ : Module.Basis ι K U) :
    weilHermitianGramMatrix η α E b₂ =
      (b₁.toMatrix b₂)ᵀ * weilHermitianGramMatrix η α E b₁ *
        (((b₁.toMatrix b₂)ᵀ).map σ.toRingHom)ᵀ := by
  ext i j
  rw [weilHermitianGramMatrix_apply, ← b₁.sum_repr (b₂ i), ← b₁.sum_repr (b₂ j),
    weilHermitianForm_sum_left]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    weilHermitianGramMatrix_apply, Module.Basis.toMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [weilHermitianForm_sum_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hη (b₁.repr (b₂ i) l) (b₁ l), ← hη (b₁.repr (b₂ j) k) (b₁ k),
    weilHermitianForm_smul_left hgen η E, weilHermitianForm_smul_right hgen η E hskew]
  change (b₁.repr (b₂ i) l) * (σ (b₁.repr (b₂ j) k) * weilHermitianForm η α E (b₁ l) (b₁ k)) =
    (b₁.repr (b₂ i) l) * weilHermitianForm η α E (b₁ l) (b₁ k) * σ (b₁.repr (b₂ j) k)
  ring

/-- Determinant transformation law under change of `K`-basis:
`det M₂ = det P * σ (det P) * det M₁` where `P = (b₁.toMatrix b₂)ᵀ`. -/
theorem det_weilHermitianGramMatrix_change_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Module K U] {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (η : K →ₐ[ℚ] Module.End ℚ U)
    (hη : ∀ (k : K) (x : U), η k x = k • x)
    (E : LinearMap.BilinForm ℚ U) (hskew : ∀ x y : U, E (η α x) y = -E x (η α y))
    (b₁ b₂ : Module.Basis ι K U) :
    (weilHermitianGramMatrix η α E b₂).det =
      (b₁.toMatrix b₂)ᵀ.det * σ (b₁.toMatrix b₂)ᵀ.det *
        (weilHermitianGramMatrix η α E b₁).det := by
  rw [weilHermitianGramMatrix_change_basis hgen η hη E hskew b₁ b₂,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose (((b₁.toMatrix b₂)ᵀ).map σ.toRingHom)]
  change _ * _ * (σ.toRingHom.mapMatrix (b₁.toMatrix b₂)ᵀ).det = _
  rw [← RingHom.map_det σ.toRingHom]
  change _ * _ * σ _ = _
  ring

omit [Algebra ℚ K] [Module ℚ U] in
private lemma det_toMatrix_transpose_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Module K U] (b₁ b₂ : Module.Basis ι K U) : (b₁.toMatrix b₂)ᵀ.det ≠ 0 := by
  rw [Matrix.det_transpose]
  have hmul : b₁.toMatrix b₂ * b₂.toMatrix b₁ = 1 := b₁.toMatrix_mul_toMatrix_flip b₂
  intro h0
  have h1 := congrArg Matrix.det hmul
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

/-- The discriminant class of the Weil Hermitian form in `ℚˣ ⧸ quadNormSubgroup σ`, computed
from an explicit `K`-basis `b`. -/
def weilHermitianDiscriminantOfBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Module K U] {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (η : K →ₐ[ℚ] Module.End ℚ U)
    (hη : ∀ (k : K) (x : U), η k x = k • x)
    {E : LinearMap.BilinForm ℚ U} (hE : E.IsAlt)
    (hskew : ∀ x y : U, E (η α x) y = -E x (η α y))
    (hnd : E.Nondegenerate) (b : Module.Basis ι K U) :
    ℚˣ ⧸ quadNormSubgroup σ :=
  let hq := exists_rat_eq_det_weilHermitianGramMatrix hgen η hE hskew b
  let q := hq.choose
  have hq0 : q ≠ 0 := by
    intro h0
    have hdet := hq.choose_spec
    change algebraMap ℚ K q = (weilHermitianGramMatrix η α E b).det at hdet
    rw [h0, map_zero] at hdet
    exact det_weilHermitianGramMatrix_ne_zero hgen η hη hE hskew hnd b hdet.symm
  QuotientGroup.mk (Units.mk0 q hq0)

theorem weilHermitianDiscriminantOfBasis_eq_mk {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Module K U] {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (η : K →ₐ[ℚ] Module.End ℚ U)
    (hη : ∀ (k : K) (x : U), η k x = k • x)
    {E : LinearMap.BilinForm ℚ U} (hE : E.IsAlt)
    (hskew : ∀ x y : U, E (η α x) y = -E x (η α y))
    (hnd : E.Nondegenerate) (b : Module.Basis ι K U) {u : ℚˣ}
    (hu : algebraMap ℚ K (u : ℚ) = (weilHermitianGramMatrix η α E b).det) :
    weilHermitianDiscriminantOfBasis hgen η hη hE hskew hnd b = QuotientGroup.mk u := by
  dsimp only [weilHermitianDiscriminantOfBasis]
  have hspec := (exists_rat_eq_det_weilHermitianGramMatrix hgen η hE hskew b).choose_spec
  have heq : (exists_rat_eq_det_weilHermitianGramMatrix hgen η hE hskew b).choose = (u : ℚ) :=
    (algebraMap ℚ K).injective (hspec.trans hu.symm)
  congr 1
  exact Units.ext heq

/-- **Basis invariance of the Weil Hermitian discriminant** across any two `K`-bases (possibly
indexed by different finite types). -/
theorem weilHermitianDiscriminantOfBasis_eq {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Module K U] {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (η : K →ₐ[ℚ] Module.End ℚ U)
    (hη : ∀ (k : K) (x : U), η k x = k • x)
    {E : LinearMap.BilinForm ℚ U} (hE : E.IsAlt)
    (hskew : ∀ x y : U, E (η α x) y = -E x (η α y))
    (hnd : E.Nondegenerate) (b₁ : Module.Basis ι₁ K U) (b₂ : Module.Basis ι₂ K U) :
    weilHermitianDiscriminantOfBasis hgen η hη hE hskew hnd b₁ =
      weilHermitianDiscriminantOfBasis hgen η hη hE hskew hnd b₂ := by
  let e : ι₂ ≃ ι₁ := b₂.indexEquiv b₁
  let b₂' : Module.Basis ι₁ K U := b₂.reindex e
  have hdet_reindex : (weilHermitianGramMatrix η α E b₂').det =
      (weilHermitianGramMatrix η α E b₂).det := by
    have hM : weilHermitianGramMatrix η α E b₂' =
        Matrix.reindex e e (weilHermitianGramMatrix η α E b₂) := by
      ext i j
      simp [b₂', weilHermitianGramMatrix_apply]
    rw [hM, Matrix.det_reindex_self]
  obtain ⟨q₁, hq₁⟩ := exists_rat_eq_det_weilHermitianGramMatrix hgen η hE hskew b₁
  obtain ⟨q₂, hq₂⟩ := exists_rat_eq_det_weilHermitianGramMatrix hgen η hE hskew b₂
  have hq₁0 : q₁ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hq₁
    exact det_weilHermitianGramMatrix_ne_zero hgen η hη hE hskew hnd b₁ hq₁.symm
  have hq₂0 : q₂ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hq₂
    exact det_weilHermitianGramMatrix_ne_zero hgen η hη hE hskew hnd b₂ hq₂.symm
  let u₁ : ℚˣ := Units.mk0 q₁ hq₁0
  let u₂ : ℚˣ := Units.mk0 q₂ hq₂0
  have hu₁_eq : algebraMap ℚ K (u₁ : ℚ) = (weilHermitianGramMatrix η α E b₁).det := hq₁
  have hu₂_eq : algebraMap ℚ K (u₂ : ℚ) = (weilHermitianGramMatrix η α E b₂).det := hq₂
  rw [weilHermitianDiscriminantOfBasis_eq_mk hgen η hη hE hskew hnd b₁ hu₁_eq,
    weilHermitianDiscriminantOfBasis_eq_mk hgen η hη hE hskew hnd b₂ hu₂_eq,
    QuotientGroup.eq, mem_quadNormSubgroup_iff]
  have hPne := det_toMatrix_transpose_ne_zero b₁ b₂'
  refine ⟨Units.mk0 (b₁.toMatrix b₂')ᵀ.det hPne, ?_⟩
  have hchg := det_weilHermitianGramMatrix_change_basis hgen η hη E hskew b₁ b₂'
  rw [hdet_reindex, ← hq₁, ← hq₂] at hchg
  have hu₁ : algebraMap ℚ K q₁ ≠ 0 := by
    rw [hq₁]; exact det_weilHermitianGramMatrix_ne_zero hgen η hη hE hskew hnd b₁
  have hinv : algebraMap ℚ K ((u₁⁻¹ : ℚˣ) : ℚ) = (algebraMap ℚ K (u₁ : ℚ))⁻¹ := by
    rw [Units.val_inv_eq_inv_val, map_inv₀]
  simp only [Units.val_mul, map_mul, hinv, Units.val_mk0]
  change (algebraMap ℚ K q₁)⁻¹ * algebraMap ℚ K q₂ = _
  rw [hchg]
  field_simp [hu₁]

/-- The **Weil Hermitian discriminant** in `ℚˣ ⧸ quadNormSubgroup σ` for a finite-dimensional
`K`-space `U`, independent of the choice of `K`-basis. -/
def weilHermitianDiscriminant [Module K U] [FiniteDimensional K U]
    {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (η : K →ₐ[ℚ] Module.End ℚ U)
    (hη : ∀ (k : K) (x : U), η k x = k • x)
    {E : LinearMap.BilinForm ℚ U} (hE : E.IsAlt)
    (hskew : ∀ x y : U, E (η α x) y = -E x (η α y))
    (hnd : E.Nondegenerate) : ℚˣ ⧸ quadNormSubgroup σ :=
  weilHermitianDiscriminantOfBasis hgen η hη hE hskew hnd (Module.finBasis K U)

theorem weilHermitianDiscriminant_def [Module K U] [FiniteDimensional K U]
    {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (η : K →ₐ[ℚ] Module.End ℚ U)
    (hη : ∀ (k : K) (x : U), η k x = k • x)
    {E : LinearMap.BilinForm ℚ U} (hE : E.IsAlt)
    (hskew : ∀ x y : U, E (η α x) y = -E x (η α y))
    (hnd : E.Nondegenerate) :
    weilHermitianDiscriminant hgen η hη hE hskew hnd =
      weilHermitianDiscriminantOfBasis hgen η hη hE hskew hnd (Module.finBasis K U) := by rfl

/-- `weilHermitianDiscriminant` coincides with `weilHermitianDiscriminantOfBasis` for any
`K`-basis `b` of `U`. -/
theorem weilHermitianDiscriminant_eq_of_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Module K U] [FiniteDimensional K U] {d : ℚ} {σ : K ≃ₐ[ℚ] K} {α : K}
    (hgen : IsImaginaryQuadraticGen d σ α) (η : K →ₐ[ℚ] Module.End ℚ U)
    (hη : ∀ (k : K) (x : U), η k x = k • x)
    {E : LinearMap.BilinForm ℚ U} (hE : E.IsAlt)
    (hskew : ∀ x y : U, E (η α x) y = -E x (η α y))
    (hnd : E.Nondegenerate) (b : Module.Basis ι K U) :
    weilHermitianDiscriminant hgen η hη hE hskew hnd =
      weilHermitianDiscriminantOfBasis hgen η hη hE hskew hnd b :=
  weilHermitianDiscriminantOfBasis_eq hgen η hη hE hskew hnd (Module.finBasis K U) b

end WeilHermitianField

/-! ### Part 3: Complex abelian varieties of Weil type -/

section WeilTypeDef

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  (Γ : Submodule ℤ V) [DiscreteTopology Γ] [IsZLattice ℝ Γ]

private def ratAnalyticRepBilin :
    ℚ →ₗ[ℤ] ComplexTorusEnd Γ →ₗ[ℤ] Module.End ℂ V where
  toFun q :=
    { toFun := fun f ↦ (q : ℂ) • analyticRep Γ f
      map_add' := fun f₁ f₂ ↦ by simp only [map_add, smul_add]
      map_smul' := fun k f ↦ by
        simp only [zsmul_eq_mul]
        change (q : ℂ) • analyticRep Γ ((k : ℤ) • f) = (k : ℤ) • ((q : ℂ) • analyticRep Γ f)
        rw [map_zsmul, smul_comm] }
  map_add' q₁ q₂ := LinearMap.ext fun f ↦ by
    simp only [Rat.cast_add, add_smul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
  map_smul' k q := LinearMap.ext fun f ↦ by
    change ((k • q : ℚ) : ℂ) • analyticRep Γ f = k • ((q : ℂ) • analyticRep Γ f)
    rw [zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast, ← zsmul_eq_mul, smul_assoc]

private lemma ratAnalyticRepLinear_tmul (q : ℚ) (f : ComplexTorusEnd Γ) :
    TensorProduct.lift (ratAnalyticRepBilin Γ) (q ⊗ₜ[ℤ] f) = (q : ℂ) • analyticRep Γ f :=
  rfl

/-- The **rational analytic representation**
`τ_a ⊗ ℚ : (ℚ ⊗[ℤ] ComplexTorusEnd Γ) →+* Module.End ℂ V`, extending `analyticRep Γ`. -/
def ratAnalyticRep : (ℚ ⊗[ℤ] ComplexTorusEnd Γ) →+* Module.End ℂ V where
  toFun := TensorProduct.lift (ratAnalyticRepBilin Γ)
  map_zero' := (TensorProduct.lift (ratAnalyticRepBilin Γ)).map_zero
  map_add' := (TensorProduct.lift (ratAnalyticRepBilin Γ)).map_add
  map_one' := by
    change TensorProduct.lift (ratAnalyticRepBilin Γ) ((1 : ℚ) ⊗ₜ[ℤ] (1 : ComplexTorusEnd Γ)) = 1
    rw [ratAnalyticRepLinear_tmul, Rat.cast_one, one_smul, map_one]
  map_mul' x y := by
    refine TensorProduct.inductionOn x (fun q₁ f₁ ↦ ?_)
      (fun x₁ x₂ hx₁ hx₂ ↦ by
        rw [add_mul, map_add, map_add, hx₁, hx₂, add_mul])
    refine TensorProduct.inductionOn y (fun q₂ f₂ ↦ ?_)
      (fun y₁ y₂ hy₁ hy₂ ↦ by
        rw [mul_add, map_add, map_add, hy₁, hy₂, mul_add])
    rw [Algebra.TensorProduct.tmul_mul_tmul, ratAnalyticRepLinear_tmul,
      ratAnalyticRepLinear_tmul, ratAnalyticRepLinear_tmul, Rat.cast_mul, map_mul,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, mul_comm (q₂ : ℂ) (q₁ : ℂ)]

@[simp, grind =] theorem ratAnalyticRep_tmul (q : ℚ) (f : ComplexTorusEnd Γ) :
    ratAnalyticRep Γ (q ⊗ₜ[ℤ] f) = (q : ℂ) • analyticRep Γ f := by
  change TensorProduct.lift (ratAnalyticRepBilin Γ) (q ⊗ₜ[ℤ] f) = (q : ℂ) • analyticRep Γ f
  rw [ratAnalyticRepLinear_tmul]

theorem ratAnalyticRep_algebraMap (q : ℚ) :
    ratAnalyticRep Γ (algebraMap ℚ (ℚ ⊗[ℤ] ComplexTorusEnd Γ) q) =
      (q : ℂ) • (1 : Module.End ℂ V) := by
  change ratAnalyticRep Γ (q ⊗ₜ[ℤ] (1 : ComplexTorusEnd Γ)) = (q : ℂ) • (1 : Module.End ℂ V)
  rw [ratAnalyticRep_tmul, map_one]

private lemma linearIndependent_one_gen {K : Type*} [Field K] [Algebra ℚ K]
    {d : ℚ} (hd : 0 < d) {α : K} (hα : α ^ 2 = algebraMap ℚ K (-d)) :
    LinearIndependent ℚ ![1, α] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : algebraMap ℚ K (c 0) + algebraMap ℚ K (c 1) * α = 0 := by
    simpa [Fin.sum_univ_two, Algebra.smul_def] using hc
  have hsq : (algebraMap ℚ K (c 1) * α) ^ 2 = (-algebraMap ℚ K (c 0)) ^ 2 := by
    have : algebraMap ℚ K (c 1) * α = -algebraMap ℚ K (c 0) := by linear_combination hc'
    rw [this]
  rw [mul_pow, hα, neg_sq, ← map_pow, ← map_mul, ← map_pow] at hsq
  have hrat : c 1 ^ 2 * (-d) = c 0 ^ 2 := (algebraMap ℚ K).injective hsq
  have hc1 : c 1 = 0 := by
    by_contra h1
    have hpos : 0 < c 1 ^ 2 := sq_pos_of_ne_zero h1
    nlinarith [sq_nonneg (c 0)]
  have hc0 : c 0 = 0 := by
    rw [hc1, map_zero, zero_mul, add_zero] at hc'
    exact (algebraMap ℚ K).injective (by simpa using hc')
  intro i
  fin_cases i <;> assumption

private lemma algebraNorm_add_mul_gen {K : Type*} [Field K] [Algebra ℚ K]
    {d : ℚ} (hd : 0 < d) {α : K} (hα : α ^ 2 = algebraMap ℚ K (-d))
    (hspan : ∀ x : K, ∃ a b : ℚ, x = algebraMap ℚ K a + algebraMap ℚ K b * α)
    (a b : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ K a + algebraMap ℚ K b * α) = a ^ 2 + d * b ^ 2 := by
  have htop : (⊤ : Submodule ℚ K) ≤ Submodule.span ℚ (Set.range ![1, α]) := by
    intro x _
    obtain ⟨u, v, rfl⟩ := hspan x
    have h0 : (![1, α] 0 : K) = 1 := rfl
    have h1 : (![1, α] 1 : K) = α := rfl
    have hx : algebraMap ℚ K u + algebraMap ℚ K v * α =
        u • (![1, α] 0 : K) + v • (![1, α] 1 : K) := by
      rw [h0, h1, Algebra.smul_def, Algebra.smul_def, mul_one]
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ u (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ v (Submodule.subset_span ⟨1, rfl⟩))
  let B : Module.Basis (Fin 2) ℚ K := Module.Basis.mk (linearIndependent_one_gen hd hα) htop
  have hB0 : B 0 = 1 := by simp [B]
  have hB1 : B 1 = α := by simp [B]
  let s : K := algebraMap ℚ K a + algebraMap ℚ K b * α
  have hs0 : s * B 0 = a • B 0 + b • B 1 := by
    rw [hB0, hB1, mul_one, Algebra.smul_def, Algebra.smul_def, mul_one]
  have hs1 : s * B 1 = (-d * b) • B 0 + a • B 1 := by
    rw [hB0, hB1, Algebra.smul_def, mul_one, Algebra.smul_def]
    calc s * α
        = algebraMap ℚ K a * α + algebraMap ℚ K b * α ^ 2 := by dsimp [s]; ring
      _ = algebraMap ℚ K a * α + algebraMap ℚ K b * algebraMap ℚ K (-d) := by rw [hα]
      _ = algebraMap ℚ K (-d * b) + algebraMap ℚ K a * α := by
        rw [map_mul, map_neg]; ring
  have hcol0 : ∀ i : Fin 2, Algebra.leftMulMatrix B s i 0 = B.repr (a • B 0 + b • B 1) i := by
    intro i
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    change B.repr (s * B 0) i = B.repr (a • B 0 + b • B 1) i
    rw [hs0]
  have hcol1 : ∀ i : Fin 2, Algebra.leftMulMatrix B s i 1 =
      B.repr ((-d * b) • B 0 + a • B 1) i := by
    intro i
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    change B.repr (s * B 1) i = B.repr ((-d * b) • B 0 + a • B 1) i
    rw [hs1]
  rw [Algebra.norm_eq_matrix_det B s, Matrix.det_fin_two, hcol0 0, hcol1 1, hcol1 0, hcol0 1]
  simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply]
  norm_num
  ring

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- A complex torus `V / Γ` is of **Weil type** (of half-dimension `n ≥ 1` and discriminant
parameter `d > 0` for `(η, α)`) if `K = ℚ(α)` with `α² = -d`, `η : K →ₐ[ℚ] End_ℚ(V / Γ)` is an
injective `ℚ`-algebra embedding, `dim_ℂ V = 2n`, and the `±(√d · i)`-eigenspaces of
`ratAnalyticRep Γ (η α)` each have complex dimension `n`. -/
def IsWeilType (n : ℕ) (d : ℚ) (η : K →ₐ[ℚ] (ℚ ⊗[ℤ] ComplexTorusEnd Γ)) (α : K) : Prop :=
  0 < d ∧
  α ^ 2 = algebraMap ℚ K (-d) ∧
  (∀ x : K, ∃ a b : ℚ, x = algebraMap ℚ K a + algebraMap ℚ K b * α) ∧
  Function.Injective η ∧
  1 ≤ n ∧
  Module.finrank ℂ V = 2 * n ∧
  Module.finrank ℂ (Module.End.eigenspace (ratAnalyticRep Γ (η α))
    ((Real.sqrt d : ℂ) * Complex.I)) = n ∧
  Module.finrank ℂ (Module.End.eigenspace (ratAnalyticRep Γ (η α))
    (-((Real.sqrt d : ℂ) * Complex.I))) = n

theorem isWeilType_def (n : ℕ) (d : ℚ) (η : K →ₐ[ℚ] (ℚ ⊗[ℤ] ComplexTorusEnd Γ)) (α : K) :
    IsWeilType Γ n d η α =
      (0 < d ∧ α ^ 2 = algebraMap ℚ K (-d) ∧
        (∀ x : K, ∃ a b : ℚ, x = algebraMap ℚ K a + algebraMap ℚ K b * α) ∧
        Function.Injective η ∧ 1 ≤ n ∧ Module.finrank ℂ V = 2 * n ∧
        Module.finrank ℂ (Module.End.eigenspace (ratAnalyticRep Γ (η α))
          ((Real.sqrt d : ℂ) * Complex.I)) = n ∧
        Module.finrank ℂ (Module.End.eigenspace (ratAnalyticRep Γ (η α))
          (-((Real.sqrt d : ℂ) * Complex.I))) = n) := by rfl

@[grind =] theorem isWeilType_iff {n : ℕ} {d : ℚ}
    {η : K →ₐ[ℚ] (ℚ ⊗[ℤ] ComplexTorusEnd Γ)} {α : K} :
    IsWeilType Γ n d η α ↔
      0 < d ∧ α ^ 2 = algebraMap ℚ K (-d) ∧
      (∀ x : K, ∃ a b : ℚ, x = algebraMap ℚ K a + algebraMap ℚ K b * α) ∧
      Function.Injective η ∧ 1 ≤ n ∧ Module.finrank ℂ V = 2 * n ∧
      Module.finrank ℂ (Module.End.eigenspace (ratAnalyticRep Γ (η α))
        ((Real.sqrt d : ℂ) * Complex.I)) = n ∧
      Module.finrank ℂ (Module.End.eigenspace (ratAnalyticRep Γ (η α))
        (-((Real.sqrt d : ℂ) * Complex.I))) = n := by rfl

/-- A **polarized complex abelian variety of Weil type** consists of a Hermitian polarization `H`
on `(V, Γ)` together with a Weil-type action `η` whose generator `α` acts skew-Hermitianly with
respect to `H`. -/
def IsPolarizedWeilType (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (n : ℕ) (d : ℚ)
    (η : K →ₐ[ℚ] (ℚ ⊗[ℤ] ComplexTorusEnd Γ)) (α : K) : Prop :=
  IsHermitianPolarization Γ H ∧
  IsWeilType Γ n d η α ∧
  ∀ x y : V, H (ratAnalyticRep Γ (η α) x) y = -H x (ratAnalyticRep Γ (η α) y)

theorem isPolarizedWeilType_def (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (n : ℕ) (d : ℚ)
    (η : K →ₐ[ℚ] (ℚ ⊗[ℤ] ComplexTorusEnd Γ)) (α : K) :
    IsPolarizedWeilType Γ H n d η α =
      (IsHermitianPolarization Γ H ∧ IsWeilType Γ n d η α ∧
        ∀ x y : V, H (ratAnalyticRep Γ (η α) x) y = -H x (ratAnalyticRep Γ (η α) y)) := by rfl

@[grind =] theorem isPolarizedWeilType_iff {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {n : ℕ} {d : ℚ}
    {η : K →ₐ[ℚ] (ℚ ⊗[ℤ] ComplexTorusEnd Γ)} {α : K} :
    IsPolarizedWeilType Γ H n d η α ↔
      IsHermitianPolarization Γ H ∧ IsWeilType Γ n d η α ∧
      ∀ x y : V, H (ratAnalyticRep Γ (η α) x) y = -H x (ratAnalyticRep Γ (η α) y) := by rfl

/-- Norm scaling of the polarization Hermitian form under arbitrary `k ∈ K`:
`H (η(k) x) (η(k) y) = Nm_{K/ℚ}(k) * H x y`. -/
theorem IsPolarizedWeilType.hermitian_norm_scaling {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {n : ℕ} {d : ℚ}
    {η : K →ₐ[ℚ] (ℚ ⊗[ℤ] ComplexTorusEnd Γ)} {α : K}
    (h : IsPolarizedWeilType Γ H n d η α) (k : K) (x y : V) :
    H (ratAnalyticRep Γ (η k) x) (ratAnalyticRep Γ (η k) y) =
      ((Algebra.norm ℚ k : ℚ) : ℂ) * H x y := by
  have hd : 0 < d := h.2.1.1
  have hα : α ^ 2 = algebraMap ℚ K (-d) := h.2.1.2.1
  have hspan : ∀ z : K, ∃ a b : ℚ, z = algebraMap ℚ K a + algebraMap ℚ K b * α := h.2.1.2.2.1
  obtain ⟨a, b, rfl⟩ := hspan k
  rw [algebraNorm_add_mul_gen hd hα hspan a b]
  set T : Module.End ℂ V := ratAnalyticRep Γ (η α)
  have hrat : ∀ q : ℚ,
      ratAnalyticRep Γ (η (algebraMap ℚ K q)) = (q : ℂ) • (1 : Module.End ℂ V) :=
    fun q ↦ by
      rw [AlgHom.commutes, ratAnalyticRep_algebraMap]
  have hTsq : ∀ z : V, T (T z) = ((-d : ℚ) : ℂ) • z := fun z ↦ by
    change (T * T) z = _
    rw [← map_mul, ← map_mul, ← sq, hα, hrat (-d), LinearMap.smul_apply, one_apply_eq_self]
  have hact : ∀ z : V,
      ratAnalyticRep Γ (η (algebraMap ℚ K a + algebraMap ℚ K b * α)) z =
        (a : ℂ) • z + (b : ℂ) • T z := fun z ↦ by
    simp only [map_add, map_mul, hrat, LinearMap.add_apply, mul_apply_eq_comp,
      LinearMap.smul_apply, one_apply_eq_self, T]
  have hTT : H (T x) (T y) = (d : ℂ) * H x y := by
    rw [h.2.2 x (T y), hTsq y, LinearMap.map_smulₛₗ, smul_eq_mul]
    simp only [Rat.cast_neg, map_neg, map_ratCast]
    ring
  have hskew : H (T x) y = -H x (T y) := h.2.2 x y
  rw [hact x, hact y, map_add H, LinearMap.add_apply, map_add, map_add,
    H.map_smul, H.map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]
  simp only [smul_eq_mul, map_ratCast, hskew, hTT, Rat.cast_add, Rat.cast_pow, Rat.cast_mul]
  ring

end WeilTypeDef

/-! ### Part 4: Explicit polarized Weil-type witness on `GaussianPiTorus (2 * n)` -/

section GaussianWitness

private def gaussianWeilDiagMatrix (n : ℕ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) GaussianInt :=
  Matrix.diagonal fun i : Fin (2 * n) ↦ if i.1 < n then (⟨0, 1⟩ : GaussianInt) else ⟨0, -1⟩

private lemma gaussianWeilDiagMatrix_mul_self (n : ℕ) :
    gaussianWeilDiagMatrix n * gaussianWeilDiagMatrix n = -1 := by
  ext i j
  · simp only [gaussianWeilDiagMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.neg_apply, Matrix.one_apply]
    split_ifs <;> decide
  · simp only [gaussianWeilDiagMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.neg_apply, Matrix.one_apply]
    split_ifs <;> decide

private def gaussianWeilEnd (n : ℕ) : ComplexTorusEnd (gaussianPiLattice (2 * n)) :=
  (complexTorusEndGaussianPiEquiv (2 * n)).symm (gaussianWeilDiagMatrix n)

private lemma gaussianWeilEnd_mul_self (n : ℕ) :
    gaussianWeilEnd n * gaussianWeilEnd n = -1 := by
  simp only [gaussianWeilEnd, ← map_mul, gaussianWeilDiagMatrix_mul_self, map_neg, map_one]

/-- The explicit `ℚ`-algebra homomorphism
`QuadraticAlgebra ℚ (-1) 0 →ₐ[ℚ] (ℚ ⊗[ℤ] ComplexTorusEnd (gaussianPiLattice (2 * n)))`
sending `ω = √(-1)` to the diagonal endomorphism acting as `+i` on the first `n` coordinates
and `-i` on the last `n` coordinates. -/
def gaussianPiWeilAlgHom (n : ℕ) :
    QuadraticAlgebra ℚ (-1) 0 →ₐ[ℚ] (ℚ ⊗[ℤ] ComplexTorusEnd (gaussianPiLattice (2 * n))) :=
  QuadraticAlgebra.lift
    ⟨(1 : ℚ) ⊗ₜ[ℤ] ((complexTorusEndGaussianPiEquiv (2 * n)).symm
      (Matrix.diagonal fun i : Fin (2 * n) ↦
        if i.1 < n then (⟨0, 1⟩ : GaussianInt) else ⟨0, -1⟩)),
      by
        change ((1 : ℚ) ⊗ₜ[ℤ] gaussianWeilEnd n) * ((1 : ℚ) ⊗ₜ[ℤ] gaussianWeilEnd n) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, gaussianWeilEnd_mul_self]
        simp [Algebra.TensorProduct.one_def, TensorProduct.tmul_neg]⟩

theorem gaussianPiWeilAlgHom_def (n : ℕ) :
    gaussianPiWeilAlgHom n =
      QuadraticAlgebra.lift
        ⟨(1 : ℚ) ⊗ₜ[ℤ] ((complexTorusEndGaussianPiEquiv (2 * n)).symm
          (Matrix.diagonal fun i : Fin (2 * n) ↦
            if i.1 < n then (⟨0, 1⟩ : GaussianInt) else ⟨0, -1⟩)),
          by
            change ((1 : ℚ) ⊗ₜ[ℤ] gaussianWeilEnd n) * ((1 : ℚ) ⊗ₜ[ℤ] gaussianWeilEnd n) = _
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, gaussianWeilEnd_mul_self]
            simp [Algebra.TensorProduct.one_def, TensorProduct.tmul_neg]⟩ := by rfl

@[simp, grind =] theorem gaussianPiWeilAlgHom_omega (n : ℕ) :
    gaussianPiWeilAlgHom n QuadraticAlgebra.omega =
      (1 : ℚ) ⊗ₜ[ℤ] ((complexTorusEndGaussianPiEquiv (2 * n)).symm
        (Matrix.diagonal fun i : Fin (2 * n) ↦
          if i.1 < n then (⟨0, 1⟩ : GaussianInt) else ⟨0, -1⟩)) := by
  rw [gaussianPiWeilAlgHom_def]
  simp

private lemma ratAnalyticRep_gaussianPiWeilAlgHom_omega_apply (n : ℕ) (x : Fin (2 * n) → ℂ)
    (i : Fin (2 * n)) :
    ratAnalyticRep (gaussianPiLattice (2 * n))
        (gaussianPiWeilAlgHom n QuadraticAlgebra.omega) x i =
      (if i.1 < n then Complex.I else -Complex.I) * x i := by
  rw [gaussianPiWeilAlgHom_omega]
  change ratAnalyticRep (gaussianPiLattice (2 * n)) ((1 : ℚ) ⊗ₜ[ℤ] gaussianWeilEnd n) x i = _
  rw [ratAnalyticRep_tmul, Rat.cast_one, one_smul]
  have hmat : LinearMap.toMatrixAlgEquiv' (analyticRep _ (gaussianWeilEnd n)) =
      (gaussianWeilDiagMatrix n).map GaussianInt.toComplex := by
    ext a b
    rw [← complexTorusEndGaussianPiEquiv_apply, gaussianWeilEnd, RingEquiv.apply_symm_apply,
      Matrix.map_apply]
  have heq : analyticRep _ (gaussianWeilEnd n) =
      Matrix.toLinAlgEquiv' ((gaussianWeilDiagMatrix n).map GaussianInt.toComplex) := by
    apply LinearMap.toMatrixAlgEquiv'.injective
    rw [hmat, LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv']
  rw [heq, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.map_apply, gaussianWeilDiagMatrix, Matrix.diagonal_apply_eq]
    split_ifs <;> simp [GaussianInt.toComplex_def]
  · intro j _ hji
    simp [Matrix.map_apply, gaussianWeilDiagMatrix, Matrix.diagonal_apply_ne _ hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma gaussianPiWeilAlgHom_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (gaussianPiWeilAlgHom n) := by
  have : Fact (¬ IsSquare (-1 : ℚ)) := ⟨not_isSquare_neg_of_pos one_pos⟩
  have hne : (1 : ℚ ⊗[ℤ] ComplexTorusEnd (gaussianPiLattice (2 * n))) ≠ 0 := by
    intro h10
    have hrep := congrArg (ratAnalyticRep (gaussianPiLattice (2 * n))) h10
    rw [map_one, map_zero] at hrep
    let v : Fin (2 * n) → ℂ := fun _ ↦ 1
    have hv := congrFun (LinearMap.congr_fun hrep v) ⟨0, by omega⟩
    simp [v] at hv
  have : Nontrivial (ℚ ⊗[ℤ] ComplexTorusEnd (gaussianPiLattice (2 * n))) := ⟨⟨1, 0, hne⟩⟩
  exact (gaussianPiWeilAlgHom n).toRingHom.injective

/-- **Non-vacuity of polarized complex abelian varieties of Weil type**: for every `n ≥ 1`,
`GaussianPiTorus (2 * n)` equipped with `gaussianHermitian (2 * n)` and `gaussianPiWeilAlgHom n`
is a polarized complex abelian `2n`-fold of Weil type for `K = QuadraticAlgebra ℚ (-1) 0`. -/
theorem isPolarizedWeilType_gaussianPi (n : ℕ) (hn : 1 ≤ n) :
    have : Fact (¬ IsSquare (-1 : ℚ)) := ⟨not_isSquare_neg_of_pos one_pos⟩
    IsPolarizedWeilType (gaussianPiLattice (2 * n)) (gaussianHermitian (2 * n)) n 1
      (gaussianPiWeilAlgHom n) QuadraticAlgebra.omega := by
  have : Fact (¬ IsSquare (-1 : ℚ)) := ⟨not_isSquare_neg_of_pos one_pos⟩
  have hsq : (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (-1) 0) ^ 2 =
      algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0) (-1) := by
    simp [QuadraticAlgebra.omega_pow_two_eq_add]
  have hspan : ∀ x : QuadraticAlgebra ℚ (-1) 0,
      ∃ a b : ℚ, x = algebraMap ℚ _ a + algebraMap ℚ _ b * QuadraticAlgebra.omega := fun x ↦ by
    refine ⟨x.re, x.im, ?_⟩
    ext <;> simp
  refine ⟨(isPrincipalPolarization_gaussianHermitian (2 * n)).isHermitianPolarization,
    ⟨one_pos, hsq, hspan, gaussianPiWeilAlgHom_injective hn, hn,
      Module.finrank_fin_fun ℂ, ?_, ?_⟩, ?_⟩
  · have hsqrt : ((Real.sqrt (1 : ℚ) : ℂ) * Complex.I) = Complex.I := by simp
    rw [hsqrt]
    let E := Module.End.eigenspace
      (ratAnalyticRep (gaussianPiLattice (2 * n)) (gaussianPiWeilAlgHom n QuadraticAlgebra.omega))
      Complex.I
    let e : (Fin n → ℂ) ≃ₗ[ℂ] E :=
      { toFun := fun v ↦ ⟨fun i ↦ if h : i.1 < n then v ⟨i.1, h⟩ else 0, by
          rw [Module.End.mem_eigenspace_iff]
          ext i
          rw [ratAnalyticRep_gaussianPiWeilAlgHom_omega_apply, Pi.smul_apply, smul_eq_mul]
          split_ifs with h <;> simp⟩
        invFun := fun w i ↦ w.1 ⟨i.1, by omega⟩
        map_add' := fun _ _ ↦ Subtype.ext (funext fun i ↦ by dsimp; split_ifs <;> simp)
        map_smul' := fun _ _ ↦ Subtype.ext (funext fun i ↦ by dsimp; split_ifs <;> simp)
        left_inv := fun v ↦ funext fun i ↦ by simp
        right_inv := fun w ↦ Subtype.ext (funext fun i ↦ by
          dsimp
          split_ifs with h
          · rfl
          · have hw := congrFun (Module.End.mem_eigenspace_iff.mp w.2) i
            rw [ratAnalyticRep_gaussianPiWeilAlgHom_omega_apply, Pi.smul_apply, smul_eq_mul] at hw
            simp only [h, ↓reduceIte] at hw
            have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
            have h0 : ((2 : ℂ) * Complex.I) * w.1 i = 0 := by linear_combination -hw
            exact ((mul_eq_zero.mp h0).resolve_left h2I).symm) }
    rw [← e.finrank_eq, Module.finrank_fin_fun ℂ]
  · have hsqrt : (-((Real.sqrt (1 : ℚ) : ℂ) * Complex.I)) = -Complex.I := by simp
    rw [hsqrt]
    let E := Module.End.eigenspace
      (ratAnalyticRep (gaussianPiLattice (2 * n)) (gaussianPiWeilAlgHom n QuadraticAlgebra.omega))
      (-Complex.I)
    let e : (Fin n → ℂ) ≃ₗ[ℂ] E :=
      { toFun := fun v ↦ ⟨fun i ↦ if h : i.1 < n then 0 else v ⟨i.1 - n, by omega⟩, by
          rw [Module.End.mem_eigenspace_iff]
          ext i
          rw [ratAnalyticRep_gaussianPiWeilAlgHom_omega_apply, Pi.smul_apply, smul_eq_mul]
          split_ifs with h <;> simp⟩
        invFun := fun w i ↦ w.1 ⟨i.1 + n, by omega⟩
        map_add' := fun _ _ ↦ Subtype.ext (funext fun i ↦ by dsimp; split_ifs <;> simp)
        map_smul' := fun _ _ ↦ Subtype.ext (funext fun i ↦ by dsimp; split_ifs <;> simp)
        left_inv := fun v ↦ funext fun i ↦ by
          have hnot : ¬ (i.1 + n < n) := by omega
          simp [hnot]
        right_inv := fun w ↦ Subtype.ext (funext fun i ↦ by
          dsimp
          split_ifs with h
          · have hw := congrFun (Module.End.mem_eigenspace_iff.mp w.2) i
            rw [ratAnalyticRep_gaussianPiWeilAlgHom_omega_apply, Pi.smul_apply, smul_eq_mul] at hw
            simp only [h, ↓reduceIte] at hw
            have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
            have h0 : ((2 : ℂ) * Complex.I) * w.1 i = 0 := by linear_combination hw
            exact ((mul_eq_zero.mp h0).resolve_left h2I).symm
          · exact congrArg w.1 (Fin.ext (by dsimp; omega))) }
    rw [← e.finrank_eq, Module.finrank_fin_fun ℂ]
  · intro x y
    simp only [gaussianHermitian_apply, ratAnalyticRep_gaussianPiWeilAlgHom_omega_apply,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [Complex.conj_I] <;> ring

/-- Explicit polarized Weil-type abelian fourfold (`n = 2`) on `GaussianPiTorus 4`. -/
theorem isPolarizedWeilType_gaussianPi_fourfold :
    have : Fact (¬ IsSquare (-1 : ℚ)) := ⟨not_isSquare_neg_of_pos one_pos⟩
    IsPolarizedWeilType (gaussianPiLattice 4) (gaussianHermitian 4) 2 1
      (gaussianPiWeilAlgHom 2) QuadraticAlgebra.omega :=
  isPolarizedWeilType_gaussianPi 2 (by decide)

end GaussianWitness

end
end PaperLib.AlgebraicGeometry
