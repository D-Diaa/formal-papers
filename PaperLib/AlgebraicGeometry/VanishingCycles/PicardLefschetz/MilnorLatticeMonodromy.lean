/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Milnor Lattices, Picard–Lefschetz Monodromy Reflections, ADE Coxeter Spectra, and Thom–Sebastiani

Lattice-theoretic and algebraic foundations of Picard–Lefschetz monodromy for isolated
hypersurface singularities over arbitrary commutative rings and $\mathbb{Z}$ under standard Lean
axioms (in `PaperLib.AlgebraicGeometry.PicardLefschetz`):
1. `plSign`, `plParitySign`, and `VanishingCycleLattice R L` (even symmetric & odd alternating).
2. `picardLefschetzReflection Λ hδ`, `picardLefschetz_preserves_intersectionForm`, and
   `picardLefschetzIsometryEquiv`.
3. Orthogonal commutation, braid relation
   $s_{\delta_1} s_{\delta_2} s_{\delta_1} = s_{\delta_2} s_{\delta_1} s_{\delta_2}$, and
   conjugation naturality.
4. ADE Milnor lattices ($A_k$, $D_k$, $E_6$ via `Matrix.toBilin'` and `-CartanMatrix.{A,D}`
   bridges), Coxeter monodromy traces (`-1`), characteristic polynomials, and finite orders.
5. Brieskorn–Thom–Sebastiani tensor-product monodromy `thomSebastianiMonodromy` and
   $E_6 \simeq -(A_2 \otimes A_3)$.
6. Even-dimensional (`A_2`, `D_4`, `E_6`) and odd-dimensional symplectic (`Fin 2 → ℤ`) witnesses.
-/

namespace PaperLib.AlgebraicGeometry.PicardLefschetz

public section

open scoped BigOperators TensorProduct Kronecker

section SignConventions
/-- Picard–Lefschetz sign $\varepsilon(n) = (-1)^{n(n-1)/2} \in \{\pm 1\}$. -/
@[expose] def plSign (n : ℕ) : ℤ := (-1 : ℤ) ^ (n * (n - 1) / 2)
/-- Definitional formula for `plSign`. -/
theorem plSign_def (n : ℕ) : plSign n = (-1 : ℤ) ^ (n * (n - 1) / 2) := rfl
/-- The square of `plSign n` is always `1`. -/
@[simp] theorem plSign_sq (n : ℕ) : plSign n ^ 2 = 1 := by
  rw [plSign_def, ← pow_mul, mul_comm, pow_mul]; norm_num
/-- `plSign n * plSign n = 1`. -/
@[simp] theorem plSign_mul_self (n : ℕ) : plSign n * plSign n = 1 := by rw [← sq, plSign_sq]
/-- For even fiber dimension $n = 2m$, $\varepsilon(2m) = (-1)^m$. -/
theorem plSign_even_eq (m : ℕ) : plSign (2 * m) = (-1 : ℤ) ^ m := by
  rw [plSign_def, show 2 * m * (2 * m - 1) / 2 = m * (2 * m - 1) by
    rw [mul_assoc, Nat.mul_div_right _ (by decide)]]
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h : Even (r + r) := ⟨r, rfl⟩; exact (h.mul_right _).neg_one_pow.trans h.neg_one_pow.symm
  · have h : Odd (2 * r + 1) := ⟨r, rfl⟩
    exact (h.mul ⟨2 * r, by omega⟩).neg_one_pow.trans h.neg_one_pow.symm
/-- `plSign 0 = 1`. -/
@[simp] theorem plSign_zero : plSign 0 = 1 := by simp [plSign_def]
/-- `plSign 1 = 1`. -/
@[simp] theorem plSign_one : plSign 1 = 1 := by simp [plSign_def]
/-- `plSign 2 = -1`. -/
@[simp] theorem plSign_two : plSign 2 = -1 := by decide +kernel
/-- `plSign 3 = -1`. -/
@[simp] theorem plSign_three : plSign 3 = -1 := by decide +kernel
/-- Intersection parity sign $(-1)^n \in \{\pm 1\}$ on $H_n(F; R)$. -/
@[expose] def plParitySign (n : ℕ) : ℤ := (-1 : ℤ) ^ n
/-- Definitional formula for `plParitySign`. -/
theorem plParitySign_def (n : ℕ) : plParitySign n = (-1 : ℤ) ^ n := rfl
/-- When $n$ is even, `plParitySign n = 1`. -/
@[simp] theorem plParitySign_even {n : ℕ} (hn : Even n) : plParitySign n = 1 := hn.neg_one_pow
/-- When $n$ is odd, `plParitySign n = -1`. -/
@[simp] theorem plParitySign_odd {n : ℕ} (hn : Odd n) : plParitySign n = -1 := hn.neg_one_pow
/-- The square of `plParitySign n` is `1`. -/
@[simp] theorem plParitySign_sq (n : ℕ) : plParitySign n ^ 2 = 1 := by
  rw [plParitySign_def, ← pow_mul, mul_comm, pow_mul]; norm_num
end SignConventions
section LatticeStructure
universe u v
/-- A vanishing-cycle lattice on an `R`-module `L`: bilinear intersection form of parity
`fiberDim : ℕ` together with distinguished vanishing cycles `δ ∈ vanishingCycles`. -/
@[ext] structure VanishingCycleLattice (R : Type u) [CommRing R] (L : Type v)
    [AddCommGroup L] [Module R L] where
  /-- Dimension $n$ of the Milnor fiber. -/
  fiberDim : ℕ
  /-- Intersection bilinear form $\langle -, - \rangle : L \times L \to R$. -/
  form : LinearMap.BilinForm R L
  /-- Parity symmetry $\langle y, x \rangle = (-1)^n \langle x, y \rangle$. -/
  form_symm_parity : ∀ x y : L, form y x = ((-1 : ℤ) ^ fiberDim) • form x y
  /-- Alternating property $\langle x, x \rangle = 0$ in odd fiber dimension. -/
  form_alt_of_odd : Odd fiberDim → ∀ x : L, form x x = 0
  /-- Distinguished set of vanishing cycles in `L`. -/
  vanishingCycles : Set L
  /-- Self-intersection of any vanishing cycle. -/
  self_intersection : ∀ δ ∈ vanishingCycles,
    form δ δ = if Even fiberDim then (2 * plSign fiberDim) • (1 : R) else 0
namespace VanishingCycleLattice
variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
/-- Symmetry predicate for the intersection form of a vanishing-cycle lattice. -/
@[expose] def IsEvenSymmetric (Λ : VanishingCycleLattice R L) : Prop := Λ.form.IsSymm
/-- Definitional unfolding of `IsEvenSymmetric`. -/
theorem isEvenSymmetric_def (Λ : VanishingCycleLattice R L) : Λ.IsEvenSymmetric = Λ.form.IsSymm :=
  rfl
/-- Skew-symmetry / alternating predicate for a vanishing-cycle lattice. -/
@[expose] def IsSkewSymmetric (Λ : VanishingCycleLattice R L) : Prop := Λ.form.IsAlt
/-- Definitional unfolding of `IsSkewSymmetric`. -/
theorem isSkewSymmetric_def (Λ : VanishingCycleLattice R L) : Λ.IsSkewSymmetric = Λ.form.IsAlt :=
  rfl
/-- When `Even Λ.fiberDim`, the intersection form is symmetric (`Λ.form.IsSymm`). -/
theorem isEvenSymmetric_of_even (Λ : VanishingCycleLattice R L) (h : Even Λ.fiberDim) :
    Λ.IsEvenSymmetric :=
  ⟨fun x y ↦ by have hs := Λ.form_symm_parity y x; rwa [h.neg_one_pow, one_zsmul] at hs⟩
/-- When `Odd Λ.fiberDim`, the intersection form is alternating (`Λ.form.IsAlt`). -/
theorem isSkewSymmetric_of_odd (Λ : VanishingCycleLattice R L) (h : Odd Λ.fiberDim) :
    Λ.IsSkewSymmetric := Λ.form_alt_of_odd h
/-- Symmetry identity `Λ.form y x = Λ.form x y` when `Even Λ.fiberDim`. -/
theorem form_symm_of_even (Λ : VanishingCycleLattice R L) (h : Even Λ.fiberDim) (x y : L) :
    Λ.form y x = Λ.form x y := by
  have hs := Λ.form_symm_parity x y; rwa [h.neg_one_pow, one_zsmul] at hs
/-- Skew-symmetry identity `Λ.form y x = - Λ.form x y` when `Odd Λ.fiberDim`. -/
theorem form_skew_of_odd (Λ : VanishingCycleLattice R L) (h : Odd Λ.fiberDim) (x y : L) :
    Λ.form y x = -Λ.form x y := by
  have hs := Λ.form_symm_parity x y; rwa [h.neg_one_pow, neg_one_zsmul] at hs
/-- Orthogonality is symmetric in any vanishing-cycle lattice. -/
theorem form_eq_zero_comm (Λ : VanishingCycleLattice R L) {x y : L} (h : Λ.form x y = 0) :
    Λ.form y x = 0 := by rw [Λ.form_symm_parity x y, h, smul_zero]
/-- Simplified self-intersection formula for even fiber dimension. -/
theorem self_intersection_even (Λ : VanishingCycleLattice R L) (h : Even Λ.fiberDim) {δ : L}
    (hδ : δ ∈ Λ.vanishingCycles) : Λ.form δ δ = (2 * plSign Λ.fiberDim) • (1 : R) := by
  rw [Λ.self_intersection δ hδ, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
/-- Simplified self-intersection formula for odd fiber dimension. -/
theorem self_intersection_odd (Λ : VanishingCycleLattice R L) (h : Odd Λ.fiberDim) {δ : L}
    (hδ : δ ∈ Λ.vanishingCycles) : Λ.form δ δ = 0 := by
  rw [Λ.self_intersection δ hδ, ite_eq_right (Nat.not_even_iff_odd.mpr h)]
end VanishingCycleLattice
end LatticeStructure
section PicardLefschetzReflection
universe u v
variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
private lemma plSign_cast_sq (n : ℕ) : (plSign n : R) * (plSign n : R) = 1 := by
  rw [← Int.cast_mul, plSign_mul_self, Int.cast_one]
private lemma plRefl_coeff (Λ : VanishingCycleLattice R L) {δ : L}
    (hδ : δ ∈ Λ.vanishingCycles) (x : L) :
    plSign Λ.fiberDim • Λ.form (x - (plSign Λ.fiberDim • Λ.form x δ) • δ) δ =
      if Even Λ.fiberDim then -(plSign Λ.fiberDim • Λ.form x δ)
      else plSign Λ.fiberDim • Λ.form x δ := by
  rw [map_sub, LinearMap.sub_apply, LinearMap.BilinForm.smul_left]
  by_cases he : Even Λ.fiberDim
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd he hn), Λ.self_intersection_even he hδ]
    simp only [smul_sub, zsmul_eq_mul, mul_one, Int.cast_mul, Int.cast_ofNat]
    have hsq : (plSign Λ.fiberDim : R) * (plSign Λ.fiberDim : R) = 1 := plSign_cast_sq Λ.fiberDim
    calc (plSign Λ.fiberDim : R) * Λ.form x δ - (plSign Λ.fiberDim : R) *
          ((plSign Λ.fiberDim : R) * Λ.form x δ * (2 * (plSign Λ.fiberDim : R)))
        = (plSign Λ.fiberDim : R) * Λ.form x δ *
            (1 - 2 * ((plSign Λ.fiberDim : R) * (plSign Λ.fiberDim : R))) := by ring
      _ = -((plSign Λ.fiberDim : R) * Λ.form x δ) := by rw [hsq]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h he),
      Λ.self_intersection_odd (Nat.not_even_iff_odd.mp he) hδ]; simp
/-- Picard–Lefschetz automorphism
$s_\delta(x) = x - \varepsilon(n)\langle x, \delta\rangle\delta$. -/
@[expose] def picardLefschetzReflection (Λ : VanishingCycleLattice R L) {δ : L}
    (hδ : δ ∈ Λ.vanishingCycles) : L ≃ₗ[R] L where
  toFun x := x - (plSign Λ.fiberDim • Λ.form x δ) • δ
  map_add' x y := by simp only [map_add, LinearMap.add_apply, smul_add, add_smul]; abel
  map_smul' r x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h1 : plSign Λ.fiberDim • (r * Λ.form x δ) = r * (plSign Λ.fiberDim • Λ.form x δ) := by
      rw [zsmul_eq_mul, zsmul_eq_mul]; ring
    rw [h1, smul_sub, smul_smul]
  invFun x := if Even Λ.fiberDim then x - (plSign Λ.fiberDim • Λ.form x δ) • δ
    else x + (plSign Λ.fiberDim • Λ.form x δ) • δ
  left_inv x := by
    dsimp only; have hcoeff := plRefl_coeff Λ hδ x
    by_cases he : Even Λ.fiberDim
    · simp only [he, ite_true] at hcoeff ⊢; rw [hcoeff, neg_smul, sub_neg_eq_add]; abel
    · simp only [he, ite_false] at hcoeff ⊢; rw [hcoeff]; abel
  right_inv x := by
    dsimp only
    by_cases he : Even Λ.fiberDim
    · have hcoeff := plRefl_coeff Λ hδ x
      simp only [he, ite_true] at hcoeff ⊢; rw [hcoeff, neg_smul, sub_neg_eq_add]; abel
    · have ho : Odd Λ.fiberDim := Nat.not_even_iff_odd.mp he
      simp only [he, ite_false]; rw [map_add, LinearMap.add_apply, LinearMap.BilinForm.smul_left,
        Λ.self_intersection_odd ho hδ, mul_zero, add_zero]; abel
/-- Explicit evaluation formula for `picardLefschetzReflection`. -/
@[simp] theorem picardLefschetzReflection_apply (Λ : VanishingCycleLattice R L) {δ : L}
    (hδ : δ ∈ Λ.vanishingCycles) (x : L) :
    picardLefschetzReflection Λ hδ x = x - (plSign Λ.fiberDim • Λ.form x δ) • δ := rfl
/-- Explicit inverse evaluation formula for `picardLefschetzReflection`. -/
theorem picardLefschetzReflection_symm_apply (Λ : VanishingCycleLattice R L) {δ : L}
    (hδ : δ ∈ Λ.vanishingCycles) (x : L) :
    (picardLefschetzReflection Λ hδ).symm x =
      if Even Λ.fiberDim then x - (plSign Λ.fiberDim • Λ.form x δ) • δ
      else x + (plSign Λ.fiberDim • Λ.form x δ) • δ := rfl
/-- In even fiber dimension, $s_\delta(\delta) = -\delta$. -/
theorem picardLefschetzReflection_self_even (Λ : VanishingCycleLattice R L)
    (h : Even Λ.fiberDim) {δ : L} (hδ : δ ∈ Λ.vanishingCycles) :
    picardLefschetzReflection Λ hδ δ = -δ := by
  rw [picardLefschetzReflection_apply, Λ.self_intersection_even h hδ]
  have hsq : (plSign Λ.fiberDim : R) * (plSign Λ.fiberDim : R) = 1 := plSign_cast_sq Λ.fiberDim
  have hcoeff : (plSign Λ.fiberDim • ((2 * plSign Λ.fiberDim) • (1 : R))) = (2 : R) := by
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_one]; push_cast
    rw [mul_left_comm, hsq, mul_one]
  rw [hcoeff, two_smul]; abel
/-- In odd fiber dimension, $s_\delta(\delta) = \delta$. -/
theorem picardLefschetzReflection_self_odd (Λ : VanishingCycleLattice R L)
    (h : Odd Λ.fiberDim) {δ : L} (hδ : δ ∈ Λ.vanishingCycles) :
    picardLefschetzReflection Λ hδ δ = δ := by
  rw [picardLefschetzReflection_apply, Λ.self_intersection_odd h hδ, smul_zero, zero_smul, sub_zero]
/-- In even fiber dimension, $s_\delta$ is involutive: $s_\delta(s_\delta(x)) = x$. -/
theorem picardLefschetzReflection_involutive_of_even (Λ : VanishingCycleLattice R L)
    (h : Even Λ.fiberDim) {δ : L} (hδ : δ ∈ Λ.vanishingCycles) (x : L) :
    picardLefschetzReflection Λ hδ (picardLefschetzReflection Λ hδ x) = x := by
  have hsymm : (picardLefschetzReflection Λ hδ).symm (picardLefschetzReflection Λ hδ x) =
      picardLefschetzReflection Λ hδ (picardLefschetzReflection Λ hδ x) := by
    rw [picardLefschetzReflection_symm_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]; rfl
  rw [← hsymm]; exact (picardLefschetzReflection Λ hδ).symm_apply_apply x
/-- In even fiber dimension, $(s_\delta)^2 = 1$ in `L ≃ₗ[R] L`. -/
theorem picardLefschetzReflection_sq_of_even (Λ : VanishingCycleLattice R L)
    (h : Even Λ.fiberDim) {δ : L} (hδ : δ ∈ Λ.vanishingCycles) :
    picardLefschetzReflection Λ hδ ^ 2 = 1 := by
  ext x; rw [pow_apply_eq_iterate]; exact picardLefschetzReflection_involutive_of_even Λ h hδ x
/-- In odd fiber dimension,
$s_\delta^k(x) = x - k\,\varepsilon(n)\,\langle x, \delta\rangle\delta$. -/
theorem picardLefschetzReflection_pow_of_odd (Λ : VanishingCycleLattice R L)
    (h : Odd Λ.fiberDim) {δ : L} (hδ : δ ∈ Λ.vanishingCycles) (k : ℕ) (x : L) :
    (picardLefschetzReflection Λ hδ ^ k) x =
      x - (k : ℤ) • (plSign Λ.fiberDim • Λ.form x δ) • δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, picardLefschetzReflection_apply, map_sub,
      LinearMap.sub_apply, LinearMap.BilinForm.smul_left_of_tower, LinearMap.BilinForm.smul_left,
      Λ.self_intersection_odd h hδ]
    simp only [mul_zero, smul_zero, sub_zero]
    rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, add_zsmul, one_zsmul]; abel
/-- Any vector orthogonal to $\delta$ is fixed by $s_\delta$. -/
theorem picardLefschetzReflection_of_ortho (Λ : VanishingCycleLattice R L) {δ : L}
    (hδ : δ ∈ Λ.vanishingCycles) {x : L} (hx : Λ.form x δ = 0) :
    picardLefschetzReflection Λ hδ x = x := by
  rw [picardLefschetzReflection_apply, hx, smul_zero, zero_smul, sub_zero]
/-- Every Picard–Lefschetz reflection preserves $\langle -, - \rangle$. -/
theorem picardLefschetz_preserves_intersectionForm (Λ : VanishingCycleLattice R L) {δ : L}
    (hδ : δ ∈ Λ.vanishingCycles) (x y : L) :
    Λ.form (picardLefschetzReflection Λ hδ x) (picardLefschetzReflection Λ hδ y) = Λ.form x y := by
  simp only [picardLefschetzReflection_apply, map_sub, LinearMap.sub_apply,
    LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
  set ε : R := (plSign Λ.fiberDim : R)
  have hε : ∀ r : R, plSign Λ.fiberDim • r = ε * r := fun r ↦ zsmul_eq_mul r (plSign Λ.fiberDim)
  rw [hε, hε]
  by_cases he : Even Λ.fiberDim
  · have hyx : Λ.form δ y = Λ.form y δ := Λ.form_symm_of_even he y δ
    have hδδ : Λ.form δ δ = 2 * ε := by
      rw [Λ.self_intersection_even he hδ, zsmul_eq_mul, mul_one]; push_cast; rfl
    have hε2 : ε * ε = 1 := plSign_cast_sq Λ.fiberDim
    rw [hyx, hδδ]
    calc (Λ.form x y - ε * Λ.form x δ * Λ.form y δ) -
          (ε * Λ.form y δ * Λ.form x δ - ε * Λ.form y δ * (ε * Λ.form x δ * (2 * ε)))
        = Λ.form x y - 2 * ε * Λ.form x δ * Λ.form y δ +
            2 * (ε * ε) * ε * Λ.form x δ * Λ.form y δ := by ring
      _ = Λ.form x y := by rw [hε2]; ring
  · have ho : Odd Λ.fiberDim := Nat.not_even_iff_odd.mp he
    rw [Λ.form_skew_of_odd ho y δ, Λ.self_intersection_odd ho hδ]; ring
/-- The Picard–Lefschetz reflection $s_\delta$ bundled as a bilinear-form isometry equivalence. -/
@[expose] def picardLefschetzIsometryEquiv (Λ : VanishingCycleLattice R L) {δ : L}
    (hδ : δ ∈ Λ.vanishingCycles) : Λ.form.IsometryEquiv Λ.form where
  toLinearEquiv := picardLefschetzReflection Λ hδ
  map_app' x y := picardLefschetz_preserves_intersectionForm Λ hδ x y
/-- Applying `picardLefschetzIsometryEquiv` matches `picardLefschetzReflection`. -/
@[simp] theorem picardLefschetzIsometryEquiv_apply (Λ : VanishingCycleLattice R L) {δ : L}
    (hδ : δ ∈ Λ.vanishingCycles) (x : L) :
    picardLefschetzIsometryEquiv Λ hδ x = picardLefschetzReflection Λ hδ x := rfl
end PicardLefschetzReflection
section CommutationAndBraid
universe u v
variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
/-- **Orthogonal commutation**: if $\langle \delta_1, \delta_2 \rangle = 0$, then
$s_{\delta_1}$ and $s_{\delta_2}$ commute in all fiber dimensions. -/
theorem picardLefschetzReflection_comm_of_ortho (Λ : VanishingCycleLattice R L)
    {δ₁ δ₂ : L} (h₁ : δ₁ ∈ Λ.vanishingCycles) (h₂ : δ₂ ∈ Λ.vanishingCycles)
    (hortho : Λ.form δ₁ δ₂ = 0) (x : L) :
    picardLefschetzReflection Λ h₁ (picardLefschetzReflection Λ h₂ x) =
      picardLefschetzReflection Λ h₂ (picardLefschetzReflection Λ h₁ x) := by
  have hortho' : Λ.form δ₂ δ₁ = 0 := Λ.form_eq_zero_comm hortho
  simp only [picardLefschetzReflection_apply, map_sub, LinearMap.BilinForm.smul_left,
    hortho, hortho', mul_zero, smul_zero, sub_zero, zsmul_eq_mul, zero_smul]; abel
private lemma braid_ring_even (ε a b u : R) (hε : ε ^ 2 = 1) (hu : u ^ 2 = 1) :
    -(ε * a) - ε * (a + -(ε * a) * (2 * ε) + -(ε * (b + -(ε * a) * u)) * u) =
      -(ε * (a + -(ε * b) * u)) ∧
    -(ε * (b + -(ε * a) * u)) =
      -(ε * b) - ε * (b + -(ε * (a + -(ε * b) * u)) * u + -(ε * b) * (2 * ε)) := by
  refine ⟨?_, ?_⟩
  · have h1 : -(ε * a) - ε * (a + -(ε * a) * (2 * ε) + -(ε * (b + -(ε * a) * u)) * u) =
        (-2 * ε + 2 * ε ^ 2 * ε - ε ^ 2 * ε * u ^ 2) * a + ε ^ 2 * b * u := by ring
    have h2 : -(ε * (a + -(ε * b) * u)) = -(ε * a) + ε ^ 2 * b * u := by ring
    rw [h1, h2, hε, hu]; ring
  · have h1 : -(ε * (b + -(ε * a) * u)) = -(ε * b) + ε ^ 2 * a * u := by ring
    have h2 : -(ε * b) - ε * (b + -(ε * (a + -(ε * b) * u)) * u + -(ε * b) * (2 * ε)) =
        (-2 * ε + 2 * ε ^ 2 * ε - ε ^ 2 * ε * u ^ 2) * b + ε ^ 2 * a * u := by ring
    rw [h1, h2, hε, hu]; ring
private lemma braid_ring_odd (ε a b u : R) (hε : ε ^ 2 = 1) (hu : u ^ 2 = 1) :
    -(ε * a) - ε * (a + -(ε * (b + -(ε * a) * u)) * -u) =
      -(ε * (a + -(ε * b) * -u)) ∧
    -(ε * (b + -(ε * a) * u)) =
      -(ε * b) - ε * (b + -(ε * (a + -(ε * b) * -u)) * u) := by
  refine ⟨?_, ?_⟩
  · have h1 : -(ε * a) - ε * (a + -(ε * (b + -(ε * a) * u)) * -u) =
        (-2 * ε + ε ^ 2 * ε * u ^ 2) * a - ε ^ 2 * b * u := by ring
    have h2 : -(ε * (a + -(ε * b) * -u)) = -(ε * a) - ε ^ 2 * b * u := by ring
    rw [h1, h2, hε, hu]; ring
  · have h1 : -(ε * (b + -(ε * a) * u)) = -(ε * b) + ε ^ 2 * a * u := by ring
    have h2 : -(ε * b) - ε * (b + -(ε * (a + -(ε * b) * -u)) * u) =
        (-2 * ε + ε ^ 2 * ε * u ^ 2) * b + ε ^ 2 * a * u := by ring
    rw [h1, h2, hε, hu]; ring
/-- **Braid relation**: if $\langle \delta_1, \delta_2 \rangle \in \{1, -1\}$, then
$s_{\delta_1} s_{\delta_2} s_{\delta_1} = s_{\delta_2} s_{\delta_1} s_{\delta_2}$. -/
theorem picardLefschetzReflection_braid (Λ : VanishingCycleLattice R L)
    {δ₁ δ₂ : L} (h₁ : δ₁ ∈ Λ.vanishingCycles) (h₂ : δ₂ ∈ Λ.vanishingCycles)
    (hpair : Λ.form δ₁ δ₂ = 1 ∨ Λ.form δ₁ δ₂ = -1) (x : L) :
    picardLefschetzReflection Λ h₁
        (picardLefschetzReflection Λ h₂ (picardLefschetzReflection Λ h₁ x)) =
      picardLefschetzReflection Λ h₂
        (picardLefschetzReflection Λ h₁ (picardLefschetzReflection Λ h₂ x)) := by
  have hsq : Λ.form δ₁ δ₂ ^ 2 = 1 := by rcases hpair with h | h <;> rw [h] <;> ring
  set ε : R := (plSign Λ.fiberDim : R)
  have hε : ∀ r : R, plSign Λ.fiberDim • r = ε * r := fun r ↦ zsmul_eq_mul r (plSign Λ.fiberDim)
  have hεsq : ε ^ 2 = 1 := by rw [sq, plSign_cast_sq]
  set a := Λ.form x δ₁; set b := Λ.form x δ₂; set u := Λ.form δ₁ δ₂
  have hs1 : ∀ c₁ c₂ : R, picardLefschetzReflection Λ h₁ (x + c₁ • δ₁ + c₂ • δ₂) =
      x + (c₁ - ε * (a + c₁ * Λ.form δ₁ δ₁ + c₂ * Λ.form δ₂ δ₁)) • δ₁ + c₂ • δ₂ := fun c₁ c₂ ↦ by
    rw [picardLefschetzReflection_apply, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_left, hε]
    simp only [sub_smul, a]; abel
  have hs2 : ∀ c₁ c₂ : R, picardLefschetzReflection Λ h₂ (x + c₁ • δ₁ + c₂ • δ₂) =
      x + c₁ • δ₁ + (c₂ - ε * (b + c₁ * u + c₂ * Λ.form δ₂ δ₂)) • δ₂ := fun c₁ c₂ ↦ by
    rw [picardLefschetzReflection_apply, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_left, hε]
    simp only [sub_smul, b, u]; abel
  have hx0 : x = x + (0 : R) • δ₁ + (0 : R) • δ₂ := by simp
  conv_lhs => rw [hx0, hs1, hs2, hs1]
  conv_rhs => rw [hx0, hs2, hs1, hs2]
  by_cases he : Even Λ.fiberDim
  · have h21 : Λ.form δ₂ δ₁ = u := Λ.form_symm_of_even he δ₁ δ₂
    have h11 : Λ.form δ₁ δ₁ = 2 * ε := by
      rw [Λ.self_intersection_even he h₁, zsmul_eq_mul, mul_one]; push_cast; rfl
    have h22 : Λ.form δ₂ δ₂ = 2 * ε := by
      rw [Λ.self_intersection_even he h₂, zsmul_eq_mul, mul_one]; push_cast; rfl
    simp only [h21, h11, h22, zero_mul, add_zero, zero_sub]
    obtain ⟨hc1, hc2⟩ := braid_ring_even ε a b u hεsq hsq; rw [hc1, hc2]
  · have ho : Odd Λ.fiberDim := Nat.not_even_iff_odd.mp he
    simp only [Λ.form_skew_of_odd ho δ₁ δ₂, Λ.self_intersection_odd ho h₁,
      Λ.self_intersection_odd ho h₂, zero_mul, mul_zero, add_zero, zero_sub]
    obtain ⟨hc1, hc2⟩ := braid_ring_odd ε a b u hεsq hsq; rw [hc1, hc2]
/-- **Conjugation naturality**:
$s_{s_{\delta_1}(\delta_2)} = s_{\delta_1} \circ s_{\delta_2} \circ s_{\delta_1}^{-1}$. -/
theorem picardLefschetzReflection_conj_braid (Λ : VanishingCycleLattice R L)
    {δ₁ δ₂ : L} (h₁ : δ₁ ∈ Λ.vanishingCycles) (h₂ : δ₂ ∈ Λ.vanishingCycles)
    (hconj : picardLefschetzReflection Λ h₁ δ₂ ∈ Λ.vanishingCycles) (x : L) :
    picardLefschetzReflection Λ hconj x =
      picardLefschetzReflection Λ h₁
        (picardLefschetzReflection Λ h₂ ((picardLefschetzReflection Λ h₁).symm x)) := by
  set f := picardLefschetzReflection Λ h₁
  have hform : Λ.form x (f δ₂) = Λ.form (f.symm x) δ₂ := by
    have := picardLefschetz_preserves_intersectionForm Λ h₁ (f.symm x) δ₂
    rwa [f.apply_symm_apply x] at this
  rw [picardLefschetzReflection_apply, hform]
  change x - (plSign Λ.fiberDim • Λ.form (f.symm x) δ₂) • f δ₂ =
    f (f.symm x - (plSign Λ.fiberDim • Λ.form (f.symm x) δ₂) • δ₂)
  rw [map_sub, map_smul, f.apply_symm_apply x]
end CommutationAndBraid
section ADEMilnorLattices
open Matrix Polynomial Finset
/-- The Dynkin intersection matrix of type $A_k$ over $\mathbb{Z}$ in fiber dimension $2$. -/
@[expose] def intersectionMatrixA (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j ↦
    if i = j then -2 else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 else 0
/-- Entry formula for `intersectionMatrixA`. -/
@[simp] theorem intersectionMatrixA_apply (k : ℕ) (i j : Fin k) : intersectionMatrixA k i j =
      if i = j then -2
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 else 0 := rfl
/-- Symmetry of `intersectionMatrixA`. -/
theorem intersectionMatrixA_symm (k : ℕ) (i j : Fin k) :
    intersectionMatrixA k j i = intersectionMatrixA k i j := by
  simp only [intersectionMatrixA_apply]
  by_cases h : i = j
  · subst h; simp
  · simp only [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h),
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq (Ne.symm h)), or_comm]
/-- Bridge to Mathlib's Cartan matrix: `intersectionMatrixA k = -CartanMatrix.A k`. -/
theorem intersectionMatrixA_eq_neg_cartanMatrix (k : ℕ) :
    intersectionMatrixA k = -CartanMatrix.A k := by
  ext i j
  simp only [intersectionMatrixA_apply, Matrix.neg_apply, CartanMatrix.A, Matrix.of_apply]
  split_ifs <;> rfl
/-- The $A_k$ Milnor lattice on $\mathbb{Z}^k$ in fiber dimension $2$. -/
@[expose] def milnorLatticeA (k : ℕ) : VanishingCycleLattice ℤ (Fin k → ℤ) where
  fiberDim := 2
  form := (intersectionMatrixA k).toBilin'
  form_symm_parity x y := by
    rw [show ((-1 : ℤ) ^ 2) = 1 by norm_num, one_zsmul, Matrix.toBilin'_apply,
      Matrix.toBilin'_apply, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [intersectionMatrixA_symm]; ring
  form_alt_of_odd h := absurd h (by decide)
  vanishingCycles := Set.range fun i : Fin k ↦ Pi.single i (1 : ℤ)
  self_intersection δ hδ := by
    obtain ⟨i, rfl⟩ := hδ
    rw [Matrix.toBilin'_single, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨1, rfl⟩ hn), plSign_two]
    simp
/-- Dynkin intersection matrix of type $D_k$ ($k \ge 4$) over $\mathbb{Z}$ (`fiberDim = 2`). -/
@[expose] def intersectionMatrixD (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j ↦ if i = j then -2
    else if (((i : ℕ) + 1 = (j : ℕ) ∧ (j : ℕ) ≤ k - 2) ∨
        ((j : ℕ) + 1 = (i : ℕ) ∧ (i : ℕ) ≤ k - 2)) ∨
      (((i : ℕ) = k - 3 ∧ (j : ℕ) = k - 1) ∨ ((j : ℕ) = k - 3 ∧ (i : ℕ) = k - 1))
    then 1 else 0
/-- Entry formula for `intersectionMatrixD`. -/
@[simp] theorem intersectionMatrixD_apply (k : ℕ) (i j : Fin k) :
    intersectionMatrixD k i j = if i = j then -2
      else if (((i : ℕ) + 1 = (j : ℕ) ∧ (j : ℕ) ≤ k - 2) ∨
          ((j : ℕ) + 1 = (i : ℕ) ∧ (i : ℕ) ≤ k - 2)) ∨
        (((i : ℕ) = k - 3 ∧ (j : ℕ) = k - 1) ∨ ((j : ℕ) = k - 3 ∧ (i : ℕ) = k - 1))
      then 1 else 0 := rfl
/-- Symmetry of `intersectionMatrixD`. -/
theorem intersectionMatrixD_symm (k : ℕ) (i j : Fin k) :
    intersectionMatrixD k j i = intersectionMatrixD k i j := by
  simp only [intersectionMatrixD_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h),
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq (Ne.symm h))]
    have heqv : ((((j : ℕ) + 1 = i ∧ (i : ℕ) ≤ k - 2) ∨ ((i : ℕ) + 1 = j ∧ (j : ℕ) ≤ k - 2)) ∨
          (((j : ℕ) = k - 3 ∧ (i : ℕ) = k - 1) ∨ ((i : ℕ) = k - 3 ∧ (j : ℕ) = k - 1))) ↔
        ((((i : ℕ) + 1 = j ∧ (j : ℕ) ≤ k - 2) ∨ ((j : ℕ) + 1 = i ∧ (i : ℕ) ≤ k - 2)) ∨
          (((i : ℕ) = k - 3 ∧ (j : ℕ) = k - 1) ∨ ((j : ℕ) = k - 3 ∧ (i : ℕ) = k - 1))) := by
      tauto
    simp only [heqv]
/-- Bridge to Mathlib's Cartan matrix: `intersectionMatrixD k = -CartanMatrix.D k` for `k ≥ 4`. -/
theorem intersectionMatrixD_eq_neg_cartanMatrix {k : ℕ} (hk : 4 ≤ k) :
    intersectionMatrixD k = -CartanMatrix.D k := by
  ext i j
  simp only [intersectionMatrixD_apply, Matrix.neg_apply, CartanMatrix.D, Matrix.of_apply,
    show ¬ (k ≤ 2) by omega, ↓reduceIte]
  have hi := i.isLt; have hj := j.isLt
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]
    by_cases h : (((i : ℕ) + 1 = (j : ℕ) ∧ (j : ℕ) ≤ k - 2) ∨
        ((j : ℕ) + 1 = (i : ℕ) ∧ (i : ℕ) ≤ k - 2)) ∨
      (((i : ℕ) = k - 3 ∧ (j : ℕ) = k - 1) ∨ ((j : ℕ) = k - 3 ∧ (i : ℕ) = k - 1))
    · simp only [h, ↓reduceIte]
      rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
        split_ifs <;> first | rfl | omega
    · simp only [h, ↓reduceIte]; split_ifs <;> first | rfl | omega
/-- The $D_k$ Milnor lattice on $\mathbb{Z}^k$ in fiber dimension $2$. -/
@[expose] def milnorLatticeD (k : ℕ) : VanishingCycleLattice ℤ (Fin k → ℤ) where
  fiberDim := 2
  form := (intersectionMatrixD k).toBilin'
  form_symm_parity x y := by
    rw [show ((-1 : ℤ) ^ 2) = 1 by norm_num, one_zsmul, Matrix.toBilin'_apply,
      Matrix.toBilin'_apply, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [intersectionMatrixD_symm]; ring
  form_alt_of_odd h := absurd h (by decide)
  vanishingCycles := Set.range fun i : Fin k ↦ Pi.single i (1 : ℤ)
  self_intersection δ hδ := by
    obtain ⟨i, rfl⟩ := hδ
    rw [Matrix.toBilin'_single, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨1, rfl⟩ hn), plSign_two]
    simp
/-- The Dynkin intersection matrix of type $E_6$ over $\mathbb{Z}$ in fiber dimension $2$. -/
@[expose] def intersectionMatrixE6 : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j : Fin 6 ↦
    if i = j then -2
    else if (((i : ℕ) + 1 = (j : ℕ) ∧ (j : ℕ) ≤ 4) ∨
        ((j : ℕ) + 1 = (i : ℕ) ∧ (i : ℕ) ≤ 4)) ∨
      (((i : ℕ) = 2 ∧ (j : ℕ) = 5) ∨ ((j : ℕ) = 2 ∧ (i : ℕ) = 5)) then 1 else 0
/-- Symmetry of `intersectionMatrixE6`. -/
theorem intersectionMatrixE6_symm (i j : Fin 6) :
    intersectionMatrixE6 j i = intersectionMatrixE6 i j := by
  fin_cases i <;> fin_cases j <;> rfl
/-- The $E_6$ Milnor lattice on $\mathbb{Z}^6$ in fiber dimension $2$. -/
@[expose] def milnorLatticeE6 : VanishingCycleLattice ℤ (Fin 6 → ℤ) where
  fiberDim := 2
  form := intersectionMatrixE6.toBilin'
  form_symm_parity x y := by
    rw [show ((-1 : ℤ) ^ 2) = 1 by norm_num, one_zsmul, Matrix.toBilin'_apply,
      Matrix.toBilin'_apply, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [intersectionMatrixE6_symm]; ring
  form_alt_of_odd h := absurd h (by decide)
  vanishingCycles := Set.range fun i : Fin 6 ↦ Pi.single i (1 : ℤ)
  self_intersection δ hδ := by
    obtain ⟨i, rfl⟩ := hδ
    rw [Matrix.toBilin'_single, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨1, rfl⟩ hn), plSign_two]
    simp only [zsmul_eq_mul, mul_one]; fin_cases i <;> rfl
/-- Matrix of the $i$-th simple Picard–Lefschetz reflection $s_i$ in the standard basis. -/
@[expose] def simpleReflectionMatrix {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) (i : Fin k) :
    Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun r c ↦ (if r = c then 1 else 0) + (if r = i then B c i else 0)
/-- Entry formula for `simpleReflectionMatrix`. -/
@[simp] theorem simpleReflectionMatrix_apply {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ)
    (i r c : Fin k) :
    simpleReflectionMatrix B i r c = (if r = c then 1 else 0) + (if r = i then B c i else 0) := rfl
private lemma mul_simpleReflectionMatrix_apply {k : ℕ} (M B : Matrix (Fin k) (Fin k) ℤ)
    (i r c : Fin k) : (M * simpleReflectionMatrix B i) r c = M r c + M r i * B c i := by
  rw [Matrix.mul_apply]
  have h1 : ∀ j : Fin k, M r j * simpleReflectionMatrix B i j c =
      (if j = c then M r j else 0) + (if j = i then M r j * B c i else 0) := fun j ↦ by
    simp only [simpleReflectionMatrix_apply]; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_add_distrib]; simp
/-- Matrix of `picardLefschetzReflection Λ hi` in the standard basis is
`simpleReflectionMatrix B i`. -/
theorem toMatrix'_picardLefschetzReflection {k : ℕ} (Λ : VanishingCycleLattice ℤ (Fin k → ℤ))
    (B : Matrix (Fin k) (Fin k) ℤ) (hdim : Λ.fiberDim = 2)
    (hform : ∀ x y : Fin k → ℤ, Λ.form x y = ∑ i, ∑ j, x i * B i j * y j)
    (i : Fin k) (hi : Pi.single i (1 : ℤ) ∈ Λ.vanishingCycles) :
    LinearMap.toMatrix' (picardLefschetzReflection Λ hi).toLinearMap =
      simpleReflectionMatrix B i := by
  have hsingle : ∀ a b : Fin k, Λ.form (Pi.single a (1 : ℤ)) (Pi.single b (1 : ℤ)) = B a b := by
    intro a b; rw [hform, Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b] <;> simp (config := { contextual := true }) [Pi.single_eq_of_ne]
    · intro u _ hu; refine Finset.sum_eq_zero fun v _ ↦ ?_; simp [Pi.single_eq_of_ne hu]
    · simp
  ext r c
  rw [LinearMap.toMatrix'_apply, LinearEquiv.coe_coe, picardLefschetzReflection_apply, hdim,
    plSign_two, hsingle c i]
  simp only [Pi.sub_apply, zsmul_eq_mul, neg_smul, simpleReflectionMatrix_apply]
  by_cases hrc : r = c <;> by_cases hri : r = i
  · subst hrc; subst hri; simp
  · subst hrc; simp [hri]
  · subst hri; simp [hrc]
  · simp [hrc, hri]
/-- The Coxeter monodromy matrix $M(B) = s_0 s_1 \cdots s_{k-1}$. -/
@[expose] def coxeterMonodromyMatrix {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) :
    Matrix (Fin k) (Fin k) ℤ := (List.ofFn (simpleReflectionMatrix B)).prod
/-- The Coxeter monodromy linear equivalence $s_0 \circ s_1 \circ \cdots \circ s_{k-1}$. -/
@[expose] noncomputable def coxeterMonodromyEquiv {k : ℕ} (Λ : VanishingCycleLattice ℤ (Fin k → ℤ))
    (hbasis : ∀ i : Fin k, Pi.single i (1 : ℤ) ∈ Λ.vanishingCycles) :
    (Fin k → ℤ) ≃ₗ[ℤ] (Fin k → ℤ) :=
  (List.ofFn fun i : Fin k ↦ picardLefschetzReflection Λ (hbasis i)).prod
/-- The Coxeter monodromy bundled as a `BilinForm.IsometryEquiv Λ.form Λ.form`. -/
@[expose] noncomputable def coxeterMonodromyIsometryEquiv {k : ℕ}
    (Λ : VanishingCycleLattice ℤ (Fin k → ℤ))
    (hbasis : ∀ i : Fin k, Pi.single i (1 : ℤ) ∈ Λ.vanishingCycles) :
    Λ.form.IsometryEquiv Λ.form where
  toLinearEquiv := coxeterMonodromyEquiv Λ hbasis
  map_app' := by
    have hprod : ∀ l : List ((Fin k → ℤ) ≃ₗ[ℤ] (Fin k → ℤ)),
        (∀ e ∈ l, ∀ x y, Λ.form (e x) (e y) = Λ.form x y) →
        ∀ x y, Λ.form (l.prod x) (l.prod y) = Λ.form x y := by
      intro l hl; induction l with
      | nil => intro x y; rfl
      | cons e es ih =>
        intro x y; rw [List.prod_cons, mul_apply_eq_comp, mul_apply_eq_comp]
        rw [hl e (by simp), ih (fun e' he' ↦ hl e' (by simp [he']))]
    exact hprod _ (fun e he ↦ by
      rw [List.mem_ofFn] at he; obtain ⟨i, rfl⟩ := he
      exact picardLefschetz_preserves_intersectionForm Λ (hbasis i))
/-- Matrix of `coxeterMonodromyEquiv` in the standard basis equals `coxeterMonodromyMatrix B`. -/
theorem toMatrix'_coxeterMonodromyEquiv {k : ℕ} (Λ : VanishingCycleLattice ℤ (Fin k → ℤ))
    (B : Matrix (Fin k) (Fin k) ℤ) (hdim : Λ.fiberDim = 2)
    (hform : ∀ x y : Fin k → ℤ, Λ.form x y = ∑ i, ∑ j, x i * B i j * y j)
    (hbasis : ∀ i : Fin k, Pi.single i (1 : ℤ) ∈ Λ.vanishingCycles) :
    LinearMap.toMatrix' (coxeterMonodromyEquiv Λ hbasis).toLinearMap =
      coxeterMonodromyMatrix B := by
  let φ : ((Fin k → ℤ) ≃ₗ[ℤ] (Fin k → ℤ)) →* Matrix (Fin k) (Fin k) ℤ :=
    (LinearMap.toMatrixAlgEquiv').toMonoidHom.comp
      LinearEquiv.automorphismGroup.toLinearMapMonoidHom
  change φ (List.ofFn fun i : Fin k ↦ picardLefschetzReflection Λ (hbasis i)).prod =
    (List.ofFn (simpleReflectionMatrix B)).prod
  rw [map_list_prod, List.map_ofFn]; congr 1
  exact congrArg List.ofFn
    (funext fun i ↦ toMatrix'_picardLefschetzReflection Λ B hdim hform i (hbasis i))
/-- Coxeter monodromy matrix for $A_k$. -/
@[expose] def coxeterMonodromyA (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  coxeterMonodromyMatrix (intersectionMatrixA k)
/-- Coxeter monodromy matrix for $D_k$. -/
@[expose] def coxeterMonodromyD (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  coxeterMonodromyMatrix (intersectionMatrixD k)
/-- Coxeter monodromy matrix for $E_6$. -/
@[expose] def coxeterMonodromyE6 : Matrix (Fin 6) (Fin 6) ℤ :=
  coxeterMonodromyMatrix intersectionMatrixE6
private def frobCompanion (n : ℕ) (p : ℤ[X]) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    if j.1 + 1 < n then (if i.1 = j.1 + 1 then 1 else 0) else -p.coeff i.1
private lemma frobCompanion_apply (n : ℕ) (p : ℤ[X]) (i j : Fin n) :
    frobCompanion n p i j =
      if j.1 + 1 < n then (if i.1 = j.1 + 1 then 1 else 0) else -p.coeff i.1 := rfl
private lemma charpoly_frobCompanion_succ (d : ℕ) (p : ℤ[X]) :
    (frobCompanion (d + 1) p).charpoly = X * (frobCompanion d p.divX).charpoly + C (p.coeff 0) := by
  cases d with
  | zero => simp [Matrix.charpoly, frobCompanion_apply]
  | succ m =>
    rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : (-1 : ℤ[X]) ^ (0 : Fin (m + 2)).1 * (frobCompanion (m + 2) p).charmatrix 0 0 *
        ((frobCompanion (m + 2) p).charmatrix.submatrix Fin.succ
          (0 : Fin (m + 2)).succAbove).det = X * (frobCompanion (m + 1) p.divX).charpoly := by
      have hsub : (frobCompanion (m + 2) p).charmatrix.submatrix Fin.succ
          (0 : Fin (m + 2)).succAbove = (frobCompanion (m + 1) p.divX).charmatrix := by
        ext r s; rw [Matrix.submatrix_apply, Fin.succAbove_zero]
        by_cases hrs : r = s
        · subst hrs; rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq]; congr 2
          rw [frobCompanion_apply, frobCompanion_apply, Fin.val_succ]
          by_cases hr : r.1 + 1 < m + 1
          · simp [Nat.add_lt_add_right hr 1, hr]
          · rw [ite_eq_right (by omega), ite_eq_right hr, Polynomial.coeff_divX]
        · rw [Matrix.charmatrix_apply_ne _ _ _ (Fin.succ_inj.ne.mpr hrs),
            Matrix.charmatrix_apply_ne _ _ _ hrs]; congr 2
          rw [frobCompanion_apply, frobCompanion_apply, Fin.val_succ, Fin.val_succ]
          by_cases hs : s.1 + 1 < m + 1
          · rw [ite_eq_left (by omega), ite_eq_left hs]; simp only [Nat.add_right_cancel_iff]
          · rw [ite_eq_right (by omega), ite_eq_right hs, Polynomial.coeff_divX]
      rw [Fin.val_zero, pow_zero, one_mul, Matrix.charmatrix_apply_eq,
        show frobCompanion (m + 2) p 0 0 = 0 by simp [frobCompanion_apply],
        map_zero, sub_zero, hsub, Matrix.charpoly]
    have hmid : ∑ r : Fin m, (-1 : ℤ[X]) ^ r.castSucc.succ.1 *
        (frobCompanion (m + 2) p).charmatrix 0 r.castSucc.succ *
        ((frobCompanion (m + 2) p).charmatrix.submatrix Fin.succ
          r.castSucc.succ.succAbove).det = 0 := Finset.sum_eq_zero fun r _ ↦ by
      rw [Matrix.charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero _).symm, frobCompanion_apply,
        ite_eq_left (by simp), ite_eq_right (by simp), map_zero, neg_zero, mul_zero, zero_mul]
    have hlast : (-1 : ℤ[X]) ^ (Fin.last m).succ.1 *
        (frobCompanion (m + 2) p).charmatrix 0 (Fin.last m).succ *
        ((frobCompanion (m + 2) p).charmatrix.submatrix Fin.succ
          (Fin.last m).succ.succAbove).det = C (p.coeff 0) := by
      rw [Fin.succ_last m, Fin.val_last, Matrix.charmatrix_apply_ne _ _ _ Fin.last_pos.ne,
        frobCompanion_apply, Fin.val_last, ite_eq_right (Nat.lt_irrefl _), Fin.val_zero,
        map_neg, neg_neg, Fin.succAbove_last]
      have htri : ((frobCompanion (m + 2) p).charmatrix.submatrix Fin.succ
          Fin.castSucc).IsUpperTriangular := fun r s hsr ↦ by
        have hlt : s.1 < r.1 := hsr
        rw [Matrix.submatrix_apply, Matrix.charmatrix_apply_ne _ _ _
            (fun h ↦ by have := congrArg Fin.val h; simp at this; omega),
          frobCompanion_apply, ite_eq_left (by simp; omega), ite_eq_right (by simp; omega),
          map_zero, neg_zero]
      have hdet : ((frobCompanion (m + 2) p).charmatrix.submatrix Fin.succ Fin.castSucc).det =
          (-1 : ℤ[X]) ^ (m + 1) := by
        rw [Matrix.det_of_isUpperTriangular htri]
        simp_rw [show ∀ r : Fin (m + 1),
          ((frobCompanion (m + 2) p).charmatrix.submatrix Fin.succ Fin.castSucc) r r = -1 from
          fun r ↦ by
            rw [Matrix.submatrix_apply,
              Matrix.charmatrix_apply_ne _ _ _ Fin.castSucc_lt_succ.ne.symm, frobCompanion_apply,
              ite_eq_left (by simp; omega), ite_eq_left (by simp), map_one]]
        rw [Finset.prod_const, Finset.card_fin]
      rw [hdet, mul_comm ((-1 : ℤ[X]) ^ (m + 1)) (C (p.coeff 0)), mul_assoc, ← mul_pow,
        neg_one_mul, neg_neg, one_pow, mul_one]
    rw [h0, hmid, zero_add, hlast]
private lemma charpoly_frobCompanion_of_coeff {n : ℕ} {p : ℤ[X]} (hc : p.coeff n = 1)
    (hdeg : p.degree ≤ (n : ℕ)) : (frobCompanion n p).charpoly = p := by
  have heq : ∀ m (q : ℤ[X]), (frobCompanion m q).charpoly =
      X ^ m + ∑ k : Fin m, C (q.coeff k.1) * X ^ k.1 := fun m q ↦ by
    induction m generalizing q with
    | zero =>
      rw [Matrix.charpoly_isEmpty, pow_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    | succ d ih =>
      rw [charpoly_frobCompanion_succ, ih q.divX, Fin.sum_univ_succ, Fin.val_zero, pow_zero,
        mul_one, mul_add, Finset.mul_sum,
        show ∑ i : Fin d, X * (C (q.divX.coeff i.1) * X ^ i.1) =
          ∑ i : Fin d, C (q.coeff i.succ.1) * X ^ i.succ.1 from
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Polynomial.coeff_divX, Fin.val_succ, pow_succ]; ring,
        pow_succ']; ring
  ext k; rw [heq, coeff_add, coeff_X_pow, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rcases lt_trichotomy k n with hk | rfl | hk
  · rw [ite_eq_right hk.ne, zero_add, Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
    · simp
    · intro j _ hj; exact ite_eq_right fun h ↦ hj (Fin.ext h.symm)
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_left rfl, Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega), add_zero, hc]
  · rw [ite_eq_right hk.ne', zero_add, Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)]
    exact (coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hdeg (WithBot.coe_lt_coe.mpr hk))).symm
section ATypeComputation
private lemma list_ofFn_take_succ {α : Type*} [Monoid α] {k : ℕ} (f : Fin k → α) (m : ℕ)
    (hm : m < k) :
    ((List.ofFn f).take (m + 1)).prod = ((List.ofFn f).take m).prod * f ⟨m, hm⟩ := by
  have hlt : m < (List.ofFn f).length := by simp [hm]
  rw [List.take_succ_eq_append_getElem hlt, List.prod_append]; simp
private def partialProdA {k : ℕ} (m : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  ((List.ofFn (simpleReflectionMatrix (intersectionMatrixA k))).take m).prod
private def partialModelA (k m : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun r c ↦ if (c : ℕ) < m then
      if (c : ℕ) + 1 = m then if (r : ℕ) < m then -1 else 0
      else if (r : ℕ) = (c : ℕ) + 1 then 1 else 0
    else if (c : ℕ) = m then if (r : ℕ) < m ∨ (r : ℕ) = (c : ℕ) then 1 else 0
    else if (r : ℕ) = (c : ℕ) then 1 else 0
private lemma partialModelA_succ_entry (k m : ℕ) (hm : m < k) (r c : Fin k) :
    partialModelA k m r c +
        (if (r : ℕ) ≤ m then (1 : ℤ) else 0) * intersectionMatrixA k c ⟨m, hm⟩ =
      partialModelA k (m + 1) r c := by
  dsimp only [partialModelA, intersectionMatrixA_apply, Matrix.of_apply]
  have hcm_eq : (c = ⟨m, hm⟩) ↔ ((c : ℕ) = m) := ⟨fun h ↦ by subst h; rfl, fun h ↦ Fin.ext h⟩
  simp only [hcm_eq]; split_ifs <;> omega
private lemma partialProdA_eq_model (k m : ℕ) (hm : m ≤ k) :
    partialProdA (k := k) m = partialModelA k m := by
  induction m with
  | zero =>
    simp only [partialProdA, List.take_zero, List.prod_nil]; ext r c
    dsimp only [partialModelA, Matrix.of_apply]; rw [Matrix.one_apply]
    simp only [Fin.ext_iff]; split_ifs <;> omega
  | succ m ih =>
    have hm_lt : m < k := hm; rw [partialProdA, list_ofFn_take_succ _ m hm_lt]
    change partialProdA m * simpleReflectionMatrix (intersectionMatrixA k) ⟨m, hm_lt⟩ =
      partialModelA k (m + 1)
    rw [ih (Nat.le_of_lt hm_lt)]; ext r c; rw [mul_simpleReflectionMatrix_apply]
    have hdiag : partialModelA k m r ⟨m, hm_lt⟩ = if (r : ℕ) ≤ m then 1 else 0 := by
      dsimp only [partialModelA, Matrix.of_apply]; split_ifs <;> omega
    rw [hdiag]; exact partialModelA_succ_entry k m hm_lt r c
/-- Entry formula for the $A_k$ Coxeter monodromy matrix. -/
theorem coxeterMonodromyA_apply {k : ℕ} (r c : Fin k) : coxeterMonodromyA k r c =
      if (c : ℕ) + 1 = k then -1 else if (r : ℕ) = (c : ℕ) + 1 then 1 else 0 := by
  have hprod : coxeterMonodromyA k = partialProdA (k := k) k := by
    simp only [coxeterMonodromyA, coxeterMonodromyMatrix, partialProdA]
    rw [List.take_of_length_le (by simp)]
  rw [hprod, partialProdA_eq_model k k le_rfl]; dsimp only [partialModelA, Matrix.of_apply]
  have hrlt := r.isLt; have hclt := c.isLt; split_ifs <;> omega
/-- Explicit action of `coxeterMonodromyA k` on `Pi.single j 1` for `j.1 + 1 < k`. -/
theorem coxeterMonodromyA_mulVec_single_castSucc (m : ℕ) (j : Fin m) :
    coxeterMonodromyA (m + 1) *ᵥ Pi.single j.castSucc (1 : ℤ) = Pi.single j.succ (1 : ℤ) := by
  ext r; rw [Matrix.mulVec_single_one, Matrix.col_apply, coxeterMonodromyA_apply]
  rw [ite_eq_right (show (j.castSucc : ℕ) + 1 ≠ m + 1 by simp; omega)]
  by_cases hrs : r = j.succ
  · subst hrs; simp
  · rw [ite_eq_right (fun h ↦ hrs (Fin.ext (by simpa using h))), Pi.single_eq_of_ne hrs]
/-- Explicit action of `coxeterMonodromyA k` on the last standard basis vector `e_{k-1}`. -/
theorem coxeterMonodromyA_mulVec_single_last (m : ℕ) :
    coxeterMonodromyA (m + 1) *ᵥ Pi.single (Fin.last m) (1 : ℤ) = fun _ ↦ -1 := by
  ext r; rw [Matrix.mulVec_single_one, Matrix.col_apply, coxeterMonodromyA_apply]; simp
/-- Trace of the $A_k$ Coxeter monodromy matrix is $-1$ for all $k \ge 1$. -/
theorem trace_coxeterMonodromyA {k : ℕ} (hk : 1 ≤ k) :
    Matrix.trace (coxeterMonodromyA k) = -1 := by
  cases k with
  | zero => omega
  | succ m =>
    rw [Matrix.trace]; change ∑ i : Fin (m + 1), coxeterMonodromyA (m + 1) i i = -1
    rw [Fin.sum_univ_castSucc]
    have h0 : ∑ i : Fin m, coxeterMonodromyA (m + 1) i.castSucc i.castSucc = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [coxeterMonodromyA_apply, ite_eq_right (show (i.castSucc : ℕ) + 1 ≠ m + 1 by simp; omega),
        ite_eq_right (show (i.castSucc : ℕ) ≠ (i.castSucc : ℕ) + 1 by omega)]
    have hlast : coxeterMonodromyA (m + 1) (Fin.last m) (Fin.last m) = -1 := by
      rw [coxeterMonodromyA_apply]; simp
    rw [h0, hlast, zero_add]
private lemma coeff_sum_range_X_pow (m n : ℕ) :
    (∑ j ∈ Finset.range m, (Polynomial.X : ℤ[X]) ^ j).coeff n = if n < m then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Polynomial.coeff_add, ih, Polynomial.coeff_X_pow]
    split_ifs <;> omega
private lemma degree_sum_range_X_pow (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), (Polynomial.X : ℤ[X]) ^ j).degree ≤ (m : ℕ) := by
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  exact (Polynomial.degree_X_pow_le j).trans
    (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
/-- Characteristic polynomial of `coxeterMonodromyA k` is $\sum_{j=0}^{k} X^j$ for $k \ge 1$. -/
theorem charpoly_coxeterMonodromyA {k : ℕ} (hk : 1 ≤ k) :
    (coxeterMonodromyA k).charpoly = ∑ j ∈ Finset.range (k + 1), (Polynomial.X : ℤ[X]) ^ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let p : ℤ[X] := ∑ j ∈ Finset.range (m + 2), (Polynomial.X : ℤ[X]) ^ j
  have hp_coeff : ∀ i : ℕ, p.coeff i = if i < m + 2 then 1 else 0 :=
    coeff_sum_range_X_pow (m + 2)
  have heq : coxeterMonodromyA (m + 1) = frobCompanion (m + 1) p := by
    ext r c; rw [coxeterMonodromyA_apply r c, frobCompanion_apply]
    have hclt := c.isLt; have hrlt := r.isLt
    by_cases h1 : (c : ℕ) + 1 < m + 1
    · rw [ite_eq_left h1, ite_eq_right (by omega : (c : ℕ) + 1 ≠ m + 1)]
    · rw [ite_eq_right h1, ite_eq_left (by omega : (c : ℕ) + 1 = m + 1), hp_coeff]
      simp [show (r : ℕ) < m + 2 by omega]
  rw [heq]
  exact charpoly_frobCompanion_of_coeff (by rw [hp_coeff]; simp) (degree_sum_range_X_pow (m + 1))
/-- The $A_k$ Coxeter monodromy matrix satisfies `(coxeterMonodromyA k) ^ (k + 1) = 1`. -/
theorem pow_coxeterMonodromyA {k : ℕ} (hk : 1 ≤ k) : coxeterMonodromyA k ^ (k + 1) = 1 := by
  have hca := Matrix.aeval_self_charpoly (coxeterMonodromyA k)
  rw [charpoly_coxeterMonodromyA hk] at hca
  have hzero :
      Polynomial.aeval (coxeterMonodromyA k) ((Polynomial.X : ℤ[X]) ^ (k + 1) - 1) = 0 := by
    rw [← mul_geom_sum (Polynomial.X : ℤ[X]) (k + 1), map_mul, hca, mul_zero]
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero] at hzero; exact hzero
end ATypeComputation
section DTypeComputation
private def partialProdD {k : ℕ} (m : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  ((List.ofFn (simpleReflectionMatrix (intersectionMatrixD k))).take m).prod
private lemma partialProdD_eq_partialProdA {k : ℕ} (hk : 4 ≤ k) (m : ℕ) (hm : m ≤ k - 3) :
    partialProdD (k := k) m = partialProdA (k := k) m := by
  induction m with
  | zero => simp [partialProdD, partialProdA]
  | succ m ih =>
    have hm_lt : m < k := by omega
    rw [partialProdD, list_ofFn_take_succ _ m hm_lt, partialProdA, list_ofFn_take_succ _ m hm_lt]
    change partialProdD m * simpleReflectionMatrix (intersectionMatrixD k) ⟨m, hm_lt⟩ =
      partialProdA m * simpleReflectionMatrix (intersectionMatrixA k) ⟨m, hm_lt⟩
    rw [ih (Nat.le_of_lt hm)]; congr 1; ext r c
    rw [simpleReflectionMatrix_apply, simpleReflectionMatrix_apply,
      intersectionMatrixD_apply, intersectionMatrixA_apply]
    simp only [Fin.ext_iff]; have _hrlt := r.isLt; have hclt := c.isLt; split_ifs <;> omega
private lemma intersectionMatrixD_col_k3 {k : ℕ} (hk : 4 ≤ k) (c : Fin k) :
    intersectionMatrixD k c ⟨k - 3, by omega⟩ =
      if (c : ℕ) = k - 3 then -2
      else if (c : ℕ) = k - 4 ∨ (c : ℕ) = k - 2 ∨ (c : ℕ) = k - 1 then 1 else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  rw [intersectionMatrixD_apply]; have hc := c.isLt
  simp only [show m + 4 - 4 = m from rfl, show m + 4 - 3 = m + 1 from rfl,
    show m + 4 - 2 = m + 2 from rfl, show m + 4 - 1 = m + 3 from rfl, Fin.ext_iff]
  split_ifs <;> simp only [true_and, not_or, not_and] at * <;> omega
private lemma intersectionMatrixD_col_k2 {k : ℕ} (hk : 4 ≤ k) (c : Fin k) :
    intersectionMatrixD k c ⟨k - 2, by omega⟩ =
      if (c : ℕ) = k - 2 then -2 else if (c : ℕ) = k - 3 then 1 else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  rw [intersectionMatrixD_apply]; have hc := c.isLt
  simp only [show m + 4 - 3 = m + 1 from rfl, show m + 4 - 2 = m + 2 from rfl,
    show m + 4 - 1 = m + 3 from rfl, Fin.ext_iff]
  split_ifs <;> (try simp only [not_or, not_and] at *) <;> omega
private lemma intersectionMatrixD_col_k1 {k : ℕ} (hk : 4 ≤ k) (c : Fin k) :
    intersectionMatrixD k c ⟨k - 1, by omega⟩ =
      if (c : ℕ) = k - 1 then -2 else if (c : ℕ) = k - 3 then 1 else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  rw [intersectionMatrixD_apply]; have hc := c.isLt
  simp only [show m + 4 - 3 = m + 1 from rfl, show m + 4 - 2 = m + 2 from rfl,
    show m + 4 - 1 = m + 3 from rfl, Fin.ext_iff]
  split_ifs <;> simp only [and_true, not_or, not_and] at * <;> omega
private lemma partialProdD_sub_three {k : ℕ} (hk : 4 ≤ k) (r c : Fin k) :
    partialProdD (k := k) (k - 3) r c = if (c : ℕ) < k - 4 then
        if (r : ℕ) = (c : ℕ) + 1 then 1 else 0
      else if (c : ℕ) = k - 4 then if (r : ℕ) < k - 3 then -1 else 0
      else if (c : ℕ) = k - 3 then if (r : ℕ) ≤ k - 3 then 1 else 0
      else if (r : ℕ) = (c : ℕ) then 1 else 0 := by
  rw [partialProdD_eq_partialProdA hk (k - 3) le_rfl, partialProdA_eq_model k (k - 3) (by omega)]
  dsimp [partialModelA]; have hr := r.isLt; have hc := c.isLt; split_ifs <;> omega
private lemma partialProdD_sub_three_col_k3 {k : ℕ} (hk : 4 ≤ k) (r : Fin k) :
    partialProdD (k := k) (k - 3) r ⟨k - 3, by omega⟩ = if (r : ℕ) ≤ k - 3 then 1 else 0 := by
  rw [partialProdD_sub_three hk]; dsimp only; split_ifs <;> omega
private lemma partialProdD_sub_two {k : ℕ} (hk : 4 ≤ k) (r c : Fin k) :
    partialProdD (k := k) (k - 2) r c = if (c : ℕ) ≤ k - 4 then
        if (r : ℕ) = (c : ℕ) + 1 then 1 else 0
      else if (c : ℕ) = k - 3 then if (r : ℕ) ≤ k - 3 then -1 else 0
      else if (c : ℕ) = k - 2 then if (r : ℕ) ≤ k - 2 then 1 else 0
      else if (r : ℕ) = k - 2 then 0 else 1 := by
  have hstep : partialProdD (k := k) (k - 2) = partialProdD (k := k) (k - 3) *
      simpleReflectionMatrix (intersectionMatrixD k) ⟨k - 3, by omega⟩ := by
    simpa [partialProdD, show k - 3 + 1 = k - 2 by omega] using
      list_ofFn_take_succ (simpleReflectionMatrix (intersectionMatrixD k)) (k - 3) (by omega)
  rw [hstep, mul_simpleReflectionMatrix_apply, partialProdD_sub_three hk,
    partialProdD_sub_three_col_k3 hk, intersectionMatrixD_col_k3 hk]
  have hr := r.isLt; have hc := c.isLt
  by_cases hc4 : (c : ℕ) ≤ k - 4
  · rw [ite_eq_left hc4]; split_ifs <;> omega
  · rw [ite_eq_right hc4, ite_eq_right (by omega), ite_eq_right (by omega)]
    split_ifs <;> omega
private lemma partialProdD_sub_two_col_k2 {k : ℕ} (hk : 4 ≤ k) (r : Fin k) :
    partialProdD (k := k) (k - 2) r ⟨k - 2, by omega⟩ = if (r : ℕ) ≤ k - 2 then 1 else 0 := by
  rw [partialProdD_sub_two hk]; dsimp only; split_ifs <;> omega
private lemma partialProdD_sub_one {k : ℕ} (hk : 4 ≤ k) (r c : Fin k) :
    partialProdD (k := k) (k - 1) r c = if (c : ℕ) ≤ k - 4 then
        if (r : ℕ) = (c : ℕ) + 1 then 1 else 0
      else if (c : ℕ) = k - 3 then if (r : ℕ) = k - 2 then 1 else 0
      else if (c : ℕ) = k - 2 then if (r : ℕ) ≤ k - 2 then -1 else 0
      else if (r : ℕ) = k - 2 then 0 else 1 := by
  have hstep : partialProdD (k := k) (k - 1) = partialProdD (k := k) (k - 2) *
      simpleReflectionMatrix (intersectionMatrixD k) ⟨k - 2, by omega⟩ := by
    simpa [partialProdD, show k - 2 + 1 = k - 1 by omega] using
      list_ofFn_take_succ (simpleReflectionMatrix (intersectionMatrixD k)) (k - 2) (by omega)
  rw [hstep, mul_simpleReflectionMatrix_apply, partialProdD_sub_two hk,
    partialProdD_sub_two_col_k2 hk, intersectionMatrixD_col_k2 hk]
  have _hr := r.isLt; have hc := c.isLt
  by_cases hc4 : (c : ℕ) ≤ k - 4
  · rw [ite_eq_left hc4, ite_eq_left hc4]; split_ifs <;> omega
  · rw [ite_eq_right hc4, ite_eq_right hc4]; split_ifs <;> omega
private lemma partialProdD_sub_one_col_k1 {k : ℕ} (hk : 4 ≤ k) (r : Fin k) :
    partialProdD (k := k) (k - 1) r ⟨k - 1, by omega⟩ = if (r : ℕ) = k - 2 then 0 else 1 := by
  rw [partialProdD_sub_one hk]; dsimp only; split_ifs <;> omega
/-- Explicit matrix formula for `coxeterMonodromyD k` (`k ≥ 4`). -/
@[expose] def coxeterModelD (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun r c ↦ if (c : ℕ) ≤ k - 4 then if (r : ℕ) = (c : ℕ) + 1 then 1 else 0
    else if (c : ℕ) = k - 3 then 1
    else if (c : ℕ) = k - 2 then if (r : ℕ) = k - 1 then 0 else -1
    else if (r : ℕ) = k - 2 then 0 else -1
/-- Entry formula for the $D_k$ Coxeter monodromy matrix (`k ≥ 4`). -/
theorem coxeterMonodromyD_apply {k : ℕ} (hk : 4 ≤ k) (r c : Fin k) :
    coxeterMonodromyD k r c = coxeterModelD k r c := by
  have hprod : coxeterMonodromyD k = partialProdD (k := k) k := by
    simp only [coxeterMonodromyD, coxeterMonodromyMatrix, partialProdD]
    rw [List.take_of_length_le (by simp)]
  have hstep : partialProdD (k := k) k = partialProdD (k := k) (k - 1) *
      simpleReflectionMatrix (intersectionMatrixD k) ⟨k - 1, by omega⟩ := by
    simpa [partialProdD, show k - 1 + 1 = k by omega] using
      list_ofFn_take_succ (simpleReflectionMatrix (intersectionMatrixD k)) (k - 1) (by omega)
  rw [hprod, hstep, mul_simpleReflectionMatrix_apply, partialProdD_sub_one hk,
    partialProdD_sub_one_col_k1 hk, intersectionMatrixD_col_k1 hk]
  dsimp [coxeterModelD]; have hr := r.isLt; have hc := c.isLt
  by_cases hc4 : (c : ℕ) ≤ k - 4
  · rw [ite_eq_left hc4, ite_eq_left hc4]; split_ifs <;> omega
  · rw [ite_eq_right hc4, ite_eq_right hc4]; split_ifs <;> omega
/-- Explicit basis action of `coxeterMonodromyD k` (`k ≥ 4`) on `Pi.single j 1` for `j ≤ k - 4`. -/
theorem coxeterMonodromyD_mulVec_single_le {k : ℕ} (hk : 4 ≤ k) (j : Fin k)
    (hj : (j : ℕ) ≤ k - 4) : coxeterMonodromyD k *ᵥ Pi.single j (1 : ℤ) =
      Pi.single ⟨(j : ℕ) + 1, by omega⟩ (1 : ℤ) := by
  ext r; rw [Matrix.mulVec_single_one, Matrix.col_apply, coxeterMonodromyD_apply hk]
  dsimp [coxeterModelD]; simp only [Pi.single_apply, Fin.ext_iff]; split_ifs <;> omega
/-- Explicit basis action of `coxeterMonodromyD k` (`k ≥ 4`) on the branch vertex `e_{k-3}`. -/
theorem coxeterMonodromyD_mulVec_single_branch {k : ℕ} (hk : 4 ≤ k) :
    coxeterMonodromyD k *ᵥ Pi.single (⟨k - 3, by omega⟩ : Fin k) (1 : ℤ) = fun _ ↦ 1 := by
  ext r; rw [Matrix.mulVec_single_one, Matrix.col_apply, coxeterMonodromyD_apply hk]
  dsimp [coxeterModelD]; split_ifs <;> omega
/-- Explicit basis action of `coxeterMonodromyD k` (`k ≥ 4`) on `e_{k-2}` and `e_{k-1}`. -/
theorem coxeterMonodromyD_mulVec_single_end {k : ℕ} (hk : 4 ≤ k) :
    (coxeterMonodromyD k *ᵥ Pi.single (⟨k - 2, by omega⟩ : Fin k) (1 : ℤ) =
      fun r : Fin k ↦ if (r : ℕ) = k - 1 then 0 else -1) ∧
    (coxeterMonodromyD k *ᵥ Pi.single (⟨k - 1, by omega⟩ : Fin k) (1 : ℤ) =
      fun r : Fin k ↦ if (r : ℕ) = k - 2 then 0 else -1) := by
  refine ⟨?_, ?_⟩ <;>
  · ext r; rw [Matrix.mulVec_single_one, Matrix.col_apply, coxeterMonodromyD_apply hk]
    dsimp [coxeterModelD]; split_ifs <;> omega
/-- Trace of the $D_k$ Coxeter monodromy matrix is $-1$ for all $k \ge 4$. -/
theorem trace_coxeterMonodromyD {k : ℕ} (hk : 4 ≤ k) :
    Matrix.trace (coxeterMonodromyD k) = -1 := by
  rw [Matrix.trace]; change ∑ i : Fin k, coxeterMonodromyD k i i = -1
  have hdiag : ∀ i : Fin k, coxeterMonodromyD k i i =
      (if i = ⟨k - 3, by omega⟩ then (1 : ℤ) else 0) +
      (if i = ⟨k - 2, by omega⟩ then (-1 : ℤ) else 0) +
      (if i = ⟨k - 1, by omega⟩ then (-1 : ℤ) else 0) := fun i ↦ by
    rw [coxeterMonodromyD_apply hk i i]; dsimp [coxeterModelD]
    have hi := i.isLt; simp only [Fin.ext_iff]; split_ifs <;> omega
  rw [Finset.sum_congr rfl fun i _ ↦ hdiag i, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; norm_num
private def conjMatrixD (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun r c ↦ if (c : ℕ) = k - 2 then
      if (r : ℕ) < k - 2 then 1 else if (r : ℕ) = k - 2 then 2 else 0
    else if (c : ℕ) = k - 1 then
      if (r : ℕ) = k - 2 then 1 else if (r : ℕ) = k - 1 then -1 else 0
    else if r = c then 1 else 0
private lemma det_conjMatrixD {k : ℕ} (hk : 4 ≤ k) : (conjMatrixD k).det = -2 := by
  have hut : (conjMatrixD k).IsUpperTriangular := fun r c hrc ↦ by
    dsimp [conjMatrixD]; have hne : r ≠ c := Fin.ne_of_gt hrc
    have _hrlt := r.isLt; have hlt : (c : ℕ) < (r : ℕ) := hrc; split_ifs <;> first | rfl | omega
  rw [Matrix.det_of_isUpperTriangular hut]
  have hdiag : ∀ i : Fin k, conjMatrixD k i i =
      if i = ⟨k - 2, by omega⟩ then (2 : ℤ) else if i = ⟨k - 1, by omega⟩ then -1 else 1 := by
    intro i; dsimp [conjMatrixD]; simp only [Fin.ext_iff]; split_ifs <;> omega
  have hkne : (⟨k - 2, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  rw [Finset.prod_congr rfl fun i _ ↦ hdiag i,
    Finset.prod_eq_mul ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ hkne]
  · simp [hkne.symm]
  · intro i _ hi; rw [ite_eq_right hi.1, ite_eq_right hi.2]
  · simp
  · simp
private noncomputable def reducedBlockD (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  frobCompanion m ((Polynomial.X : ℤ[X]) ^ m + 1)
private def reducedMatrixD (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun r c ↦ if (c : ℕ) = k - 3 then
      if (r : ℕ) = k - 2 then 1 else if (r : ℕ) = k - 1 then -1 else 0
    else if (c : ℕ) = k - 2 then
      if (r : ℕ) = 0 then -1 else if (r : ℕ) = k - 1 then -1 else 0
    else if (c : ℕ) = k - 1 then if (r : ℕ) = k - 1 then -1 else 0
    else if (r : ℕ) = (c : ℕ) + 1 then 1 else 0
private lemma coxeterMonodromyD_mulVec_ones {k : ℕ} (hk : 4 ≤ k) :
    coxeterMonodromyD k *ᵥ (fun _ ↦ (1 : ℤ)) =
      -(Pi.single (⟨0, by omega⟩ : Fin k) (1 : ℤ) : Fin k → ℤ) := by
  ext r; simp only [Matrix.mulVec, dotProduct]
  have hdecomp : ∀ j : Fin k, coxeterMonodromyD k r j * 1 =
      (if (j : ℕ) ≤ k - 4 then (if (r : ℕ) = (j : ℕ) + 1 then 1 else 0) else 0) +
      (if j = ⟨k - 3, by omega⟩ then (1 : ℤ) else 0) +
      (if j = ⟨k - 2, by omega⟩ then (if (r : ℕ) = k - 1 then 0 else -1) else 0) +
      (if j = ⟨k - 1, by omega⟩ then (if (r : ℕ) = k - 2 then 0 else -1) else 0) := fun j ↦ by
    rw [mul_one, coxeterMonodromyD_apply hk]; dsimp [coxeterModelD]
    simp only [Fin.ext_iff]; have hj := j.isLt; split_ifs <;> omega
  rw [Finset.sum_congr rfl fun j _ ↦ hdecomp j, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; have hrlt := r.isLt
  have hfirst : (∑ j : Fin k, if (j : ℕ) ≤ k - 4 then
      (if (r : ℕ) = (j : ℕ) + 1 then (1 : ℤ) else 0) else 0) =
      if (r : ℕ) = 0 ∨ (r : ℕ) = k - 2 ∨ (r : ℕ) = k - 1 then 0 else 1 := by
    by_cases hcond : (r : ℕ) = 0 ∨ (r : ℕ) = k - 2 ∨ (r : ℕ) = k - 1
    · rw [ite_eq_left hcond]; exact Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> omega
    · rw [ite_eq_right hcond]
      rw [Finset.sum_eq_single (⟨(r : ℕ) - 1, by omega⟩ : Fin k) (fun j _ hj ↦ by
          have hjv : (j : ℕ) ≠ (r : ℕ) - 1 := fun h ↦ hj (Fin.ext h)
          split_ifs <;> omega)
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      dsimp only; split_ifs <;> omega
  rw [hfirst, Pi.neg_apply]; simp only [Pi.single_apply, Fin.ext_iff]; split_ifs <;> omega
private lemma coxeterMonodromyD_mulVec_diff {k : ℕ} (hk : 4 ≤ k) : coxeterMonodromyD k *ᵥ
        (Pi.single ⟨k - 2, by omega⟩ (1 : ℤ) - Pi.single ⟨k - 1, by omega⟩ 1) =
      -(Pi.single ⟨k - 2, by omega⟩ (1 : ℤ) - Pi.single ⟨k - 1, by omega⟩ 1) := by
  ext r
  rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_single_one, Matrix.mulVec_single_one,
    Matrix.col_apply, Matrix.col_apply, coxeterMonodromyD_apply hk, coxeterMonodromyD_apply hk]
  dsimp [coxeterModelD]; simp only [Pi.single_apply, Fin.ext_iff]; split_ifs <;> omega
private lemma conjMatrixD_col_eq {k : ℕ} (hk : 4 ≤ k) (c : Fin k) : (conjMatrixD k).col c =
      if (c : ℕ) = k - 2 then (fun _ ↦ (1 : ℤ)) +
        (Pi.single ⟨k - 2, by omega⟩ (1 : ℤ) - Pi.single ⟨k - 1, by omega⟩ 1)
      else if (c : ℕ) = k - 1 then
        (Pi.single ⟨k - 2, by omega⟩ (1 : ℤ) - Pi.single ⟨k - 1, by omega⟩ 1)
      else Pi.single c (1 : ℤ) := by
  ext r; rw [Matrix.col_apply]; dsimp [conjMatrixD]; have hr := r.isLt; have hc := c.isLt
  by_cases hc2 : (c : ℕ) = k - 2
  · rw [ite_eq_left hc2, ite_eq_left hc2]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff]; split_ifs <;> omega
  · by_cases hc1 : (c : ℕ) = k - 1
    · rw [ite_eq_right hc2, ite_eq_left hc1, ite_eq_right hc2, ite_eq_left hc1]
      simp only [Pi.sub_apply, Pi.single_apply, Fin.ext_iff]; split_ifs <;> omega
    · rw [ite_eq_right hc2, ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc1, Pi.single_apply]
private lemma reducedMatrixD_col_eq {k : ℕ} (hk : 4 ≤ k) (c : Fin k) : (reducedMatrixD k).col c =
      if h : (c : ℕ) ≤ k - 4 then Pi.single ⟨(c : ℕ) + 1, by omega⟩ (1 : ℤ)
      else if (c : ℕ) = k - 3 then
        (Pi.single ⟨k - 2, by omega⟩ (1 : ℤ) - Pi.single ⟨k - 1, by omega⟩ 1)
      else if (c : ℕ) = k - 2 then (-Pi.single ⟨0, by omega⟩ 1 - Pi.single ⟨k - 1, by omega⟩ 1)
      else -Pi.single ⟨k - 1, by omega⟩ 1 := by
  ext j; rw [Matrix.col_apply]; dsimp [reducedMatrixD]; have _hj := j.isLt; have hc := c.isLt
  by_cases hc4 : (c : ℕ) ≤ k - 4
  · rw [dite_eq_left hc4, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    simp only [Pi.single_apply, Fin.ext_iff]
  · rw [dite_eq_right hc4]
    by_cases hc3 : (c : ℕ) = k - 3
    · rw [ite_eq_left hc3, ite_eq_left hc3]
      simp only [Pi.sub_apply, Pi.single_apply, Fin.ext_iff]; split_ifs <;> omega
    · rw [ite_eq_right hc3, ite_eq_right hc3]
      by_cases hc2 : (c : ℕ) = k - 2
      · rw [ite_eq_left hc2, ite_eq_left hc2]
        simp only [Pi.sub_apply, Pi.neg_apply, Pi.single_apply, Fin.ext_iff]; split_ifs <;> omega
      · have hc1 : (c : ℕ) = k - 1 := by omega
        rw [ite_eq_right hc2, ite_eq_left hc1, ite_eq_right hc2]
        simp only [Pi.neg_apply, Pi.single_apply, Fin.ext_iff]; split_ifs <;> omega
private lemma coxeterMonodromyD_mul_conjMatrixD {k : ℕ} (hk : 4 ≤ k) :
    coxeterMonodromyD k * conjMatrixD k = conjMatrixD k * reducedMatrixD k := by
  let e2 : Fin k := ⟨k - 2, by omega⟩; let e1 : Fin k := ⟨k - 1, by omega⟩
  let diff : Fin k → ℤ := Pi.single e2 1 - Pi.single e1 1
  ext r c; rw [← Matrix.col_apply (coxeterMonodromyD k * conjMatrixD k) c r,
    ← Matrix.mulVec_single_one (coxeterMonodromyD k * conjMatrixD k) c, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_single_one (conjMatrixD k) c,
    ← Matrix.col_apply (conjMatrixD k * reducedMatrixD k) c r,
    ← Matrix.mulVec_single_one (conjMatrixD k * reducedMatrixD k) c, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_single_one (reducedMatrixD k) c, reducedMatrixD_col_eq hk]
  have hQsingle : ∀ i : Fin k, (i : ℕ) ≤ k - 3 →
      conjMatrixD k *ᵥ (Pi.single i (1 : ℤ) : Fin k → ℤ) = Pi.single i (1 : ℤ) := fun i hi ↦ by
    rw [Matrix.mulVec_single_one, conjMatrixD_col_eq hk, ite_eq_right (by omega),
      ite_eq_right (by omega)]
  have hQdiff : conjMatrixD k *ᵥ diff = fun _ ↦ (1 : ℤ) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one,
      conjMatrixD_col_eq hk, conjMatrixD_col_eq hk]; simp [e2, e1, show k - 1 ≠ k - 2 by omega]
  split_ifs with hc4 hc3 hc2
  · have hQ : (conjMatrixD k).col c = Pi.single c 1 := by
      rw [conjMatrixD_col_eq hk, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hQ, coxeterMonodromyD_mulVec_single_le hk c hc4, hQsingle _ (by simp; omega)]
  · have hQ : (conjMatrixD k).col c = Pi.single (⟨k - 3, by omega⟩ : Fin k) 1 := by
      rw [conjMatrixD_col_eq hk, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact congrArg (fun x ↦ (Pi.single x (1 : ℤ) : Fin k → ℤ)) (Fin.ext hc3)
    rw [hQ, coxeterMonodromyD_mulVec_single_branch hk]; exact congrFun hQdiff.symm r
  · have hQ : (conjMatrixD k).col c = (fun _ ↦ (1 : ℤ)) + diff := by
      rw [conjMatrixD_col_eq hk, ite_eq_left hc2]
    rw [hQ, Matrix.mulVec_add, coxeterMonodromyD_mulVec_ones hk,
      coxeterMonodromyD_mulVec_diff hk, Matrix.mulVec_sub, Matrix.mulVec_neg,
      hQsingle ⟨0, by omega⟩ (by simp), Matrix.mulVec_single_one, conjMatrixD_col_eq hk]
    simp [show k - 1 ≠ k - 2 by omega]; abel
  · have hc1 : (c : ℕ) = k - 1 := by have := c.isLt; omega
    have hQ : (conjMatrixD k).col c = diff := by
      rw [conjMatrixD_col_eq hk, ite_eq_right hc2, ite_eq_left hc1]
    rw [hQ, coxeterMonodromyD_mulVec_diff hk, Matrix.mulVec_neg,
      Matrix.mulVec_single_one, conjMatrixD_col_eq hk]; simp [show k - 1 ≠ k - 2 by omega]
private def blockSplitEquiv (k : ℕ) (hk : 1 ≤ k) : Fin (k - 1) ⊕ Fin 1 ≃ Fin k :=
  finSumFinEquiv.trans (finCongr (by omega))
private lemma reducedMatrixD_fromBlocks {k : ℕ} (hk : 4 ≤ k) : (reducedMatrixD k).reindex
        (blockSplitEquiv k (by omega)).symm (blockSplitEquiv k (by omega)).symm =
      Matrix.fromBlocks (reducedBlockD (k - 1)) 0
        (Matrix.of fun (_ : Fin 1) (c : Fin (k - 1)) ↦
          if (c : ℕ) = k - 3 ∨ (c : ℕ) = k - 2 then -1 else 0)
        (-1 : Matrix (Fin 1) (Fin 1) ℤ) := by
  let e := blockSplitEquiv k (by omega)
  have hinl : ∀ i : Fin (k - 1), (e (Sum.inl i) : ℕ) = i := fun i ↦ by simp [e, blockSplitEquiv]
  have hinr : (e (Sum.inr (0 : Fin 1)) : ℕ) = k - 1 := by simp [e, blockSplitEquiv]
  ext x y; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  change reducedMatrixD k (e x) (e y) = _; dsimp [reducedMatrixD]
  rcases x with i | i <;> rcases y with j | j
  · have hi := i.isLt; have hj := j.isLt
    rw [Matrix.fromBlocks_apply₁₁]; simp only [reducedBlockD, frobCompanion_apply,
      Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one, hinl i, hinl j]
    split_ifs <;> omega
  · obtain rfl : j = 0 := Subsingleton.elim j 0; have hi := i.isLt
    rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]; simp only [hinl i, hinr]; split_ifs <;> omega
  · obtain rfl : i = 0 := Subsingleton.elim i 0; have hj := j.isLt
    rw [Matrix.fromBlocks_apply₂₁, Matrix.of_apply]; simp only [hinr, hinl j]; split_ifs <;> omega
  · obtain rfl : i = 0 := Subsingleton.elim i 0; obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.one_apply]
    simp only [hinr]; split_ifs <;> omega
/-- Characteristic polynomial of `coxeterMonodromyD k` is $(X + 1)(X^{k-1} + 1)$ for $k \ge 4$. -/
theorem charpoly_coxeterMonodromyD {k : ℕ} (hk : 4 ≤ k) : (coxeterMonodromyD k).charpoly =
      (Polynomial.X + 1) * ((Polynomial.X : ℤ[X]) ^ (k - 1) + 1) := by
  have hdet : (conjMatrixD k).det ≠ 0 := by rw [det_conjMatrixD hk]; decide
  rw [Matrix.charpoly_eq_of_mul_eq_mul hdet (coxeterMonodromyD_mul_conjMatrixD hk),
    ← Matrix.charpoly_reindex (blockSplitEquiv k (by omega)).symm (reducedMatrixD k),
    reducedMatrixD_fromBlocks hk, Matrix.charpoly_fromBlocks_zero₁₂]
  have h1 : (-1 : Matrix (Fin 1) (Fin 1) ℤ).charpoly = Polynomial.X + 1 := by
    change (-1 : Matrix (Fin 1) (Fin 1) ℤ).charmatrix.det = Polynomial.X + 1
    rw [Matrix.det_fin_one, Matrix.charmatrix_apply_eq]; simp [sub_neg_eq_add]
  have hblk : (reducedBlockD (k - 1)).charpoly = (Polynomial.X : ℤ[X]) ^ (k - 1) + 1 :=
    charpoly_frobCompanion_of_coeff
      (by simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, show k - 1 ≠ 0 by omega])
      (by simpa [Polynomial.C_1] using
        (Polynomial.degree_X_pow_add_C (by omega : 1 ≤ k - 1) (1 : ℤ)).le)
  rw [hblk, h1, mul_comm]
private lemma coxeterMonodromyD_pow_single_le {k : ℕ} (hk : 4 ≤ k) (j : ℕ) (hj : j ≤ k - 3) :
    (coxeterMonodromyD k ^ j) *ᵥ (Pi.single (⟨0, by omega⟩ : Fin k) (1 : ℤ) : Fin k → ℤ) =
      Pi.single (⟨j, by omega⟩ : Fin k) (1 : ℤ) := by
  induction j with
  | zero => rw [pow_zero, Matrix.one_mulVec]
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega)]
    exact coxeterMonodromyD_mulVec_single_le hk ⟨m, by omega⟩ (by simp; omega)
private lemma coxeterMonodromyD_pow_k_sub_one_single_le {k : ℕ} (hk : 4 ≤ k)
    (j : ℕ) (hj : j ≤ k - 3) : (coxeterMonodromyD k ^ (k - 1)) *ᵥ
        (Pi.single (⟨j, by omega⟩ : Fin k) (1 : ℤ) : Fin k → ℤ) =
      -(Pi.single (⟨j, by omega⟩ : Fin k) (1 : ℤ) : Fin k → ℤ) := by
  have h0 : (coxeterMonodromyD k ^ (k - 1)) *ᵥ
      (Pi.single (⟨0, by omega⟩ : Fin k) (1 : ℤ) : Fin k → ℤ) =
      -(Pi.single (⟨0, by omega⟩ : Fin k) (1 : ℤ) : Fin k → ℤ) := by
    rw [show k - 1 = (k - 3) + 1 + 1 by omega, pow_succ', ← Matrix.mulVec_mulVec,
      pow_succ', ← Matrix.mulVec_mulVec, coxeterMonodromyD_pow_single_le hk (k - 3) le_rfl,
      coxeterMonodromyD_mulVec_single_branch hk]
    exact coxeterMonodromyD_mulVec_ones hk
  rw [← coxeterMonodromyD_pow_single_le hk j hj, Matrix.mulVec_mulVec, ← pow_add,
    add_comm (k - 1) j, pow_add, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_neg,
    coxeterMonodromyD_pow_single_le hk j hj]
private lemma coxeterMonodromyD_pow_branches {k : ℕ} (hk : 4 ≤ k) :
    let e2 : Fin k := ⟨k - 2, by omega⟩; let e1 : Fin k := ⟨k - 1, by omega⟩
    (coxeterMonodromyD k ^ (k - 1)) *ᵥ (Pi.single e2 (1 : ℤ) + Pi.single e1 1) =
      -(Pi.single e2 (1 : ℤ) + Pi.single e1 1) := by
  intro e2 e1
  have hones : (coxeterMonodromyD k ^ (k - 1)) *ᵥ (fun _ ↦ (1 : ℤ)) = -(fun _ ↦ (1 : ℤ)) := by
    have h1 : (fun _ : Fin k ↦ (1 : ℤ)) = (coxeterMonodromyD k ^ (k - 2)) *ᵥ
        (Pi.single (⟨0, by omega⟩ : Fin k) (1 : ℤ) : Fin k → ℤ) := by
      rw [show k - 2 = (k - 3) + 1 by omega, pow_succ', ← Matrix.mulVec_mulVec,
        coxeterMonodromyD_pow_single_le hk (k - 3) le_rfl]
      exact (coxeterMonodromyD_mulVec_single_branch hk).symm
    have h0 := coxeterMonodromyD_pow_k_sub_one_single_le hk 0 (by omega)
    rw [h1, Matrix.mulVec_mulVec, ← pow_add, add_comm (k - 1) (k - 2), pow_add,
      ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_neg]
  have hsum_single : ∀ r : Fin k,
      (∑ i : Fin (k - 2), (Pi.single (⟨(i : ℕ), by omega⟩ : Fin k) (1 : ℤ) : Fin k → ℤ) r) =
        if (r : ℕ) < k - 2 then 1 else 0 := fun r ↦ by
    simp only [Pi.single_apply, Fin.ext_iff]
    by_cases hr2 : (r : ℕ) < k - 2
    · rw [ite_eq_left hr2, Finset.sum_eq_single (⟨(r : ℕ), hr2⟩ : Fin (k - 2))]
      · simp
      · intro i _ hi; exact ite_eq_right (fun h ↦ hi (Fin.ext h.symm))
      · intro hm; exact absurd (mem_univ _) hm
    · rw [ite_eq_right hr2]
      exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by have := i.isLt; omega)
  have hdecomp : Pi.single e2 (1 : ℤ) + Pi.single e1 1 = (fun _ : Fin k ↦ (1 : ℤ)) -
      ∑ i : Fin (k - 2), (Pi.single (⟨(i : ℕ), by omega⟩ : Fin k) (1 : ℤ) : Fin k → ℤ) := by
    ext r; rw [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, hsum_single r]
    have hrlt := r.isLt; simp only [Pi.single_apply, Fin.ext_iff, e2, e1]; split_ifs <;> omega
  have hsum_neg : (∑ i : Fin (k - 2), (coxeterMonodromyD k ^ (k - 1)) *ᵥ
      (Pi.single (⟨(i : ℕ), by omega⟩ : Fin k) (1 : ℤ) : Fin k → ℤ)) =
      -(∑ i : Fin (k - 2), (Pi.single (⟨(i : ℕ), by omega⟩ : Fin k) (1 : ℤ) : Fin k → ℤ)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦
      coxeterMonodromyD_pow_k_sub_one_single_le hk i (by have := i.isLt; omega)
  rw [hdecomp, Matrix.mulVec_sub, hones, Matrix.mulVec_sum, hsum_neg, sub_neg_eq_add]; abel
/-- The $D_k$ Coxeter monodromy matrix satisfies `(coxeterMonodromyD k) ^ (2 * k - 2) = 1`. -/
theorem pow_coxeterMonodromyD {k : ℕ} (hk : 4 ≤ k) : coxeterMonodromyD k ^ (2 * k - 2) = 1 := by
  let e2 : Fin k := ⟨k - 2, by omega⟩; let e1 : Fin k := ⟨k - 1, by omega⟩
  have hpow_mul : ∀ v : Fin k → ℤ, (coxeterMonodromyD k ^ (2 * k - 2)) *ᵥ v =
      (coxeterMonodromyD k ^ (k - 1)) *ᵥ ((coxeterMonodromyD k ^ (k - 1)) *ᵥ v) := fun v ↦ by
    rw [show 2 * k - 2 = (k - 1) + (k - 1) by omega, pow_add, Matrix.mulVec_mulVec]
  have hdiff_pow : ∀ m : ℕ, (coxeterMonodromyD k ^ m) *ᵥ (Pi.single e2 (1 : ℤ) - Pi.single e1 1) =
      (-1 : ℤ) ^ m • (Pi.single e2 (1 : ℤ) - Pi.single e1 1) := by
    intro m; induction m with
    | zero => rw [pow_zero, Matrix.one_mulVec, pow_zero, one_smul]
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        coxeterMonodromyD_mulVec_diff hk, smul_neg, ← neg_smul, pow_succ']; congr 1; ring
  have hsum_two : (coxeterMonodromyD k ^ (2 * k - 2)) *ᵥ
      (Pi.single e2 (1 : ℤ) + Pi.single e1 1) = Pi.single e2 (1 : ℤ) + Pi.single e1 1 := by
    rw [hpow_mul, coxeterMonodromyD_pow_branches hk, Matrix.mulVec_neg,
      coxeterMonodromyD_pow_branches hk, neg_neg]
  have hdiff_two : (coxeterMonodromyD k ^ (2 * k - 2)) *ᵥ
      (Pi.single e2 (1 : ℤ) - Pi.single e1 1) = Pi.single e2 (1 : ℤ) - Pi.single e1 1 := by
    have hev : Even (2 * k - 2) := ⟨k - 1, by omega⟩
    rw [hdiff_pow (2 * k - 2), hev.neg_one_pow, one_smul]
  have h2split : ∀ a b : Fin k → ℤ, (coxeterMonodromyD k ^ (2 * k - 2)) *ᵥ (a + b) = a + b →
      (coxeterMonodromyD k ^ (2 * k - 2)) *ᵥ (a - b) = a - b →
      (coxeterMonodromyD k ^ (2 * k - 2)) *ᵥ a = a ∧
      (coxeterMonodromyD k ^ (2 * k - 2)) *ᵥ b = b := fun a b ha hb ↦ by
    have h2c : ∀ u v : Fin k → ℤ, (2 : ℤ) • u = (2 : ℤ) • v → u = v := fun u v h ↦
      funext fun r ↦ mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (congrFun h r)
    have hab2 : (a + b) + (a - b) = (2 : ℤ) • a := by ext r; simp; ring
    have hab2' : (a + b) - (a - b) = (2 : ℤ) • b := by ext r; simp; ring
    refine ⟨h2c _ _ ?_, h2c _ _ ?_⟩
    · have h := congrArg₂ (· + ·) ha hb; rwa [← Matrix.mulVec_add, hab2, Matrix.mulVec_smul] at h
    · have h := congrArg₂ (· - ·) ha hb; rwa [← Matrix.mulVec_sub, hab2', Matrix.mulVec_smul] at h
  obtain ⟨he2_fix, he1_fix⟩ := h2split _ _ hsum_two hdiff_two
  have hpow_single : ∀ j : Fin k,
      (coxeterMonodromyD k ^ (2 * k - 2)) *ᵥ (Pi.single j (1 : ℤ) : Fin k → ℤ) =
        Pi.single j (1 : ℤ) := fun j ↦ by
    by_cases hj3 : (j : ℕ) ≤ k - 3
    · rw [show j = ⟨(j : ℕ), j.isLt⟩ from Fin.ext rfl, hpow_mul,
        coxeterMonodromyD_pow_k_sub_one_single_le hk (j : ℕ) hj3, Matrix.mulVec_neg,
        coxeterMonodromyD_pow_k_sub_one_single_le hk (j : ℕ) hj3, neg_neg]
    · by_cases hj2 : (j : ℕ) = k - 2
      · rw [show j = e2 from Fin.ext (by simp [e2, hj2])]; exact he2_fix
      · rw [show j = e1 from Fin.ext (by have := j.isLt; simp [e1]; omega)]; exact he1_fix
  ext r c; rw [Matrix.one_apply, ← Matrix.col_apply (coxeterMonodromyD k ^ (2 * k - 2)) c r,
    ← Matrix.mulVec_single_one (coxeterMonodromyD k ^ (2 * k - 2)) c, hpow_single c]
  by_cases hrc : r = c
  · subst hrc; simp
  · rw [Pi.single_eq_of_ne hrc, ite_eq_right hrc]
end DTypeComputation
section E6Computation
private def coxeterE6Explicit : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun r c : Fin 6 ↦ match r.val, c.val with
    | 0, 2 | 1, 0 | 1, 2 | 2, 1 | 2, 2 | 3, 2 | 4, 3 | 5, 2 => 1
    | 0, 4 | 0, 5 | 1, 4 | 1, 5 | 2, 4 | 2, 5 | 3, 4 | 4, 4 | 5, 5 => -1
    | _, _ => 0
private lemma coxeterMonodromyE6_eq_explicit : coxeterMonodromyE6 = coxeterE6Explicit := by
  decide +kernel
/-- Trace of the $E_6$ Coxeter monodromy matrix is $-1$. -/
theorem trace_coxeterMonodromyE6 : Matrix.trace coxeterMonodromyE6 = -1 := by
  rw [coxeterMonodromyE6_eq_explicit]; decide +kernel
private noncomputable def polyE6 : ℤ[X] :=
  (Polynomial.X : ℤ[X]) ^ 6 + Polynomial.X ^ 5 - Polynomial.X ^ 3 + Polynomial.X + 1
private def companionE6Explicit : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun r c : Fin 6 ↦ match r.val, c.val with
    | 1, 0 | 2, 1 | 3, 2 | 3, 5 | 4, 3 | 5, 4 => 1
    | 0, 5 | 1, 5 | 5, 5 => -1
    | _, _ => 0
private lemma companionE6Explicit_eq_companion :
    companionE6Explicit = frobCompanion 6 polyE6 := by
  ext r c; rw [frobCompanion_apply]
  fin_cases c <;> fin_cases r <;>
    simp [companionE6Explicit, polyE6, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one]
private lemma charpoly_companionE6 : companionE6Explicit.charpoly = polyE6 := by
  rw [companionE6Explicit_eq_companion]; refine charpoly_frobCompanion_of_coeff ?_ ?_
  · simp [polyE6, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  · refine (Polynomial.degree_le_iff_coeff_zero _ _).mpr fun m hm ↦ ?_
    have hm6 : 6 < m := WithBot.coe_lt_coe.mp hm
    simp only [polyE6, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_one]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]; ring
private def conjMatrixE6 : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun r c : Fin 6 ↦ match r.val, c.val with
    | 0, 0 | 0, 3 | 1, 1 | 1, 3 | 1, 4 | 2, 2 | 2, 3 | 2, 4 | 2, 5
    | 3, 3 | 3, 4 | 4, 4 | 5, 3 | 5, 5 => 1
    | _, _ => 0
private lemma det_conjMatrixE6 : conjMatrixE6.det = 1 := by decide +kernel
private lemma coxeterE6_mul_conj :
    coxeterE6Explicit * conjMatrixE6 = conjMatrixE6 * companionE6Explicit := by decide +kernel
/-- Characteristic polynomial of `coxeterMonodromyE6` is
$X^6 + X^5 - X^3 + X + 1 = \Phi_{12}(X) \Phi_3(X)$. -/
theorem charpoly_coxeterMonodromyE6 : coxeterMonodromyE6.charpoly =
      (Polynomial.X : ℤ[X]) ^ 6 + Polynomial.X ^ 5 - Polynomial.X ^ 3 + Polynomial.X + 1 := by
  rw [coxeterMonodromyE6_eq_explicit]
  have hdet : conjMatrixE6.det ≠ 0 := by rw [det_conjMatrixE6]; decide
  rw [Matrix.charpoly_eq_of_mul_eq_mul hdet coxeterE6_mul_conj, charpoly_companionE6, polyE6]
/-- The $E_6$ Coxeter monodromy matrix has order $12$: `coxeterMonodromyE6 ^ 12 = 1` (and
`coxeterMonodromyE6 ^ 6 ≠ 1`, `coxeterMonodromyE6 ^ 4 ≠ 1`). -/
theorem pow_coxeterMonodromyE6 :
    coxeterMonodromyE6 ^ 12 = 1 ∧ coxeterMonodromyE6 ^ 6 ≠ 1 ∧ coxeterMonodromyE6 ^ 4 ≠ 1 := by
  rw [coxeterMonodromyE6_eq_explicit]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
/-- Combined ADE Milnor lattice Coxeter monodromy spectrum and periodicity theorem for
$A_k$ ($k \ge 1$), $D_k$ ($k \ge 4$), and $E_6$. -/
theorem coxeterMonodromy_adeMilnorLattice : (∀ k : ℕ, 1 ≤ k →
      Matrix.trace (coxeterMonodromyA k) = -1 ∧
      (coxeterMonodromyA k).charpoly = ∑ j ∈ Finset.range (k + 1), (Polynomial.X : ℤ[X]) ^ j ∧
      coxeterMonodromyA k ^ (k + 1) = 1) ∧
    (∀ k : ℕ, 4 ≤ k →
      Matrix.trace (coxeterMonodromyD k) = -1 ∧
      (coxeterMonodromyD k).charpoly =
        (Polynomial.X + 1) * ((Polynomial.X : ℤ[X]) ^ (k - 1) + 1) ∧
      coxeterMonodromyD k ^ (2 * k - 2) = 1) ∧
    (Matrix.trace coxeterMonodromyE6 = -1 ∧
      coxeterMonodromyE6.charpoly =
        (Polynomial.X : ℤ[X]) ^ 6 + Polynomial.X ^ 5 - Polynomial.X ^ 3 + Polynomial.X + 1 ∧
      coxeterMonodromyE6 ^ 12 = 1) :=
  ⟨fun _ hk ↦ ⟨trace_coxeterMonodromyA hk, charpoly_coxeterMonodromyA hk, pow_coxeterMonodromyA hk⟩,
   fun _ hk ↦ ⟨trace_coxeterMonodromyD hk, charpoly_coxeterMonodromyD hk, pow_coxeterMonodromyD hk⟩,
   ⟨trace_coxeterMonodromyE6, charpoly_coxeterMonodromyE6, pow_coxeterMonodromyE6.1⟩⟩
end E6Computation
end ADEMilnorLattices
section ThomSebastianiFactorization
universe u v w
variable {R : Type u} [CommRing R]
  {L₁ : Type v} [AddCommGroup L₁] [Module R L₁] {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
  {B₁ : LinearMap.BilinForm R L₁} {B₂ : LinearMap.BilinForm R L₂}
/-- Brieskorn–Thom–Sebastiani tensor-product monodromy on `(B₁.tmul B₂)`. -/
@[expose] noncomputable def thomSebastianiMonodromy
    (h₁ : B₁.IsometryEquiv B₁) (h₂ : B₂.IsometryEquiv B₂) :
    LinearMap.BilinForm.IsometryEquiv (B₁.tmul B₂) (B₁.tmul B₂) where
  toLinearEquiv := TensorProduct.congr h₁.toLinearEquiv h₂.toLinearEquiv
  map_app' x y := by
    change (B₁.tmul B₂) ((TensorProduct.congr h₁.toLinearEquiv h₂.toLinearEquiv) x)
      ((TensorProduct.congr h₁.toLinearEquiv h₂.toLinearEquiv) y) = (B₁.tmul B₂) x y
    induction x using TensorProduct.inductionOn with
    | tmul a₁ a₂ =>
      induction y using TensorProduct.inductionOn with
      | tmul b₁ b₂ =>
        change (B₁.tmul B₂) (h₁ a₁ ⊗ₜ[R] h₂ a₂) (h₁ b₁ ⊗ₜ[R] h₂ b₂) =
          (B₁.tmul B₂) (a₁ ⊗ₜ[R] a₂) (b₁ ⊗ₜ[R] b₂)
        simp only [LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul, h₁.map_app, h₂.map_app]
      | add y₁ y₂ hy₁ hy₂ => simp only [map_add]; rw [hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply]; rw [hx₁, hx₂]
private lemma isometryEquiv_tmul_ext
    {f g : LinearMap.BilinForm.IsometryEquiv (B₁.tmul B₂) (B₁.tmul B₂)}
    (h : ∀ x y, f (x ⊗ₜ[R] y) = g (x ⊗ₜ[R] y)) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul a b => exact h a b
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add] at hz₁ hz₂ ⊢; rw [hz₁, hz₂]
/-- On pure tensors, `thomSebastianiMonodromy h₁ h₂` sends `x ⊗ₜ y` to `h₁ x ⊗ₜ h₂ y`. -/
@[simp] theorem thomSebastianiMonodromy_tmul
    (h₁ : B₁.IsometryEquiv B₁) (h₂ : B₂.IsometryEquiv B₂) (x : L₁) (y : L₂) :
    thomSebastianiMonodromy h₁ h₂ (x ⊗ₜ[R] y) = h₁ x ⊗ₜ[R] h₂ y := rfl
/-- Composition law for `thomSebastianiMonodromy`. -/
theorem thomSebastianiMonodromy_trans (h₁ g₁ : B₁.IsometryEquiv B₁) (h₂ g₂ : B₂.IsometryEquiv B₂) :
    thomSebastianiMonodromy (h₁.trans g₁) (h₂.trans g₂) =
      (thomSebastianiMonodromy h₁ h₂).trans (thomSebastianiMonodromy g₁ g₂) :=
  isometryEquiv_tmul_ext fun _ _ ↦ rfl
/-- Left/right Thom–Sebastiani factorization: `h₁ ⊗ h₂ = (id ⊗ h₂) ∘ (h₁ ⊗ id)`. -/
theorem thomSebastianiMonodromy_factor (h₁ : B₁.IsometryEquiv B₁) (h₂ : B₂.IsometryEquiv B₂) :
    thomSebastianiMonodromy h₁ h₂ =
      (thomSebastianiMonodromy h₁ (.refl B₂)).trans (thomSebastianiMonodromy (.refl B₁) h₂) :=
  isometryEquiv_tmul_ext fun _ _ ↦ rfl
/-- Commutativity of left and right Thom–Sebastiani monodromy factors. -/
theorem thomSebastianiMonodromy_comm (h₁ : B₁.IsometryEquiv B₁) (h₂ : B₂.IsometryEquiv B₂) :
    (thomSebastianiMonodromy h₁ (.refl B₂)).trans (thomSebastianiMonodromy (.refl B₁) h₂) =
      (thomSebastianiMonodromy (.refl B₁) h₂).trans (thomSebastianiMonodromy h₁ (.refl B₂)) :=
  isometryEquiv_tmul_ext fun _ _ ↦ rfl
/-- Form-preservation for powers of a `BilinForm.IsometryEquiv`. -/
theorem isometryEquiv_pow_map {L : Type v} [AddCommGroup L] [Module R L]
    {B : LinearMap.BilinForm R L} (h : B.IsometryEquiv B) (m : ℕ) (x y : L) :
    B ((h.toLinearEquiv ^ m) x) ((h.toLinearEquiv ^ m) y) = B x y := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    change B (h ((h.toLinearEquiv ^ k) x)) (h ((h.toLinearEquiv ^ k) y)) = B x y
    rw [h.map_app]; exact ih
/-- Power multiplicativity: `(h₁ ⊗ h₂)^m = h₁^m ⊗ h₂^m` for all `m : ℕ`. -/
theorem thomSebastianiMonodromy_pow (h₁ : B₁.IsometryEquiv B₁) (h₂ : B₂.IsometryEquiv B₂) (m : ℕ) :
    (thomSebastianiMonodromy h₁ h₂).toLinearEquiv ^ m =
      (thomSebastianiMonodromy
        (⟨h₁.toLinearEquiv ^ m, isometryEquiv_pow_map h₁ m⟩ : B₁.IsometryEquiv B₁)
        (⟨h₂.toLinearEquiv ^ m,
          isometryEquiv_pow_map h₂ m⟩ : B₂.IsometryEquiv B₂)).toLinearEquiv := by
  change (TensorProduct.congr h₁.toLinearEquiv h₂.toLinearEquiv) ^ m =
    TensorProduct.congr (h₁.toLinearEquiv ^ m) (h₂.toLinearEquiv ^ m)
  exact TensorProduct.congr_pow h₁.toLinearEquiv h₂.toLinearEquiv m
/-- Finite-order `lcm` bound: if `h₁^m₁ = 1` and `h₂^m₂ = 1`, then
`(thomSebastianiMonodromy h₁ h₂) ^ Nat.lcm m₁ m₂ = 1`. -/
theorem thomSebastianiMonodromy_pow_lcm (h₁ : B₁.IsometryEquiv B₁) (h₂ : B₂.IsometryEquiv B₂)
    {m₁ m₂ : ℕ} (hm₁ : h₁.toLinearEquiv ^ m₁ = 1) (hm₂ : h₂.toLinearEquiv ^ m₂ = 1) :
    (thomSebastianiMonodromy h₁ h₂).toLinearEquiv ^ Nat.lcm m₁ m₂ = 1 := by
  change (TensorProduct.congr h₁.toLinearEquiv h₂.toLinearEquiv) ^ Nat.lcm m₁ m₂ = 1
  rw [TensorProduct.congr_pow]
  obtain ⟨k₁, hk₁⟩ := Nat.dvd_lcm_left m₁ m₂; obtain ⟨k₂, hk₂⟩ := Nat.dvd_lcm_right m₁ m₂
  have hpow₁ : h₁.toLinearEquiv ^ Nat.lcm m₁ m₂ = 1 := by rw [hk₁, pow_mul, hm₁, one_pow]
  have hpow₂ : h₂.toLinearEquiv ^ Nat.lcm m₁ m₂ = 1 := by rw [hk₂, pow_mul, hm₂, one_pow]
  rw [hpow₁, hpow₂]; change TensorProduct.congr (LinearEquiv.refl R L₁) (LinearEquiv.refl R L₂) = 1
  rw [TensorProduct.congr_refl_refl]; rfl
/-- Eigenvalue multiplicativity for projective modules over an integral domain. -/
theorem thomSebastianiMonodromy_hasEigenvalue [IsDomain R]
    [Module.Projective R L₁] [Module.Projective R L₂]
    (h₁ : B₁.IsometryEquiv B₁) (h₂ : B₂.IsometryEquiv B₂) {lam₁ lam₂ : R}
    (hl₁ : Module.End.HasEigenvalue (h₁ : L₁ →ₗ[R] L₁) lam₁)
    (hl₂ : Module.End.HasEigenvalue (h₂ : L₂ →ₗ[R] L₂) lam₂) :
    Module.End.HasEigenvalue
      ((thomSebastianiMonodromy h₁ h₂ : L₁ ⊗[R] L₂ ≃ₗ[R] L₁ ⊗[R] L₂) :
        L₁ ⊗[R] L₂ →ₗ[R] L₁ ⊗[R] L₂) (lam₁ * lam₂) := by
  obtain ⟨v₁, hv₁⟩ := hl₁.exists_hasEigenvector; obtain ⟨v₂, hv₂⟩ := hl₂.exists_hasEigenvector
  have htmul_ne : v₁ ⊗ₜ[R] v₂ ≠ 0 := TauCeti.tmul_ne_zero hv₁.2 hv₂.2
  have hv1_eq : h₁ v₁ = lam₁ • v₁ := hv₁.apply_eq_smul
  have hv2_eq : h₂ v₂ = lam₂ • v₂ := hv₂.apply_eq_smul
  have happ : ((thomSebastianiMonodromy h₁ h₂ : L₁ ⊗[R] L₂ ≃ₗ[R] L₁ ⊗[R] L₂) :
      L₁ ⊗[R] L₂ →ₗ[R] L₁ ⊗[R] L₂) (v₁ ⊗ₜ[R] v₂) = (lam₁ * lam₂) • (v₁ ⊗ₜ[R] v₂) := by
    change thomSebastianiMonodromy h₁ h₂ (v₁ ⊗ₜ[R] v₂) = (lam₁ * lam₂) • (v₁ ⊗ₜ[R] v₂)
    rw [thomSebastianiMonodromy_tmul, hv1_eq, hv2_eq,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  exact ⟨v₁ ⊗ₜ[R] v₂, Module.End.mem_eigenspace_iff.mpr happ, htmul_ne⟩
/-- Trace compatibility for the Brieskorn–Thom–Sebastiani $E_6 \simeq -(A_2 \otimes A_3)$
factorization: $\mathrm{Tr}(-(M(A_2) \otimes M(A_3))) = -1 = \mathrm{Tr}(M(E_6))$. -/
theorem trace_thomSebastiani_e6_eq :
    Matrix.trace (-(Matrix.kroneckerMap (· * ·) (coxeterMonodromyA 2) (coxeterMonodromyA 3))) =
      Matrix.trace coxeterMonodromyE6 := by
  rw [Matrix.trace_neg, Matrix.trace_kronecker, trace_coxeterMonodromyA (by decide),
    trace_coxeterMonodromyA (by decide), trace_coxeterMonodromyE6]; norm_num
private def kronNegA2A3 : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℤ :=
  -(Matrix.kroneckerMap (· * ·) (coxeterMonodromyA 2) (coxeterMonodromyA 3))
private def kronNegA2A3Fin6 : Matrix (Fin 6) (Fin 6) ℤ :=
  kronNegA2A3.reindex finProdFinEquiv finProdFinEquiv
private def conjMatrixKronE6 : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun r c : Fin 6 ↦ match r.val, c.val with
    | 0, 0 | 0, 3 | 1, 3 | 1, 5 | 2, 3 | 3, 4 | 4, 5 => 1
    | 2, 2 | 4, 1 | 5, 2 => -1
    | _, _ => 0
private lemma det_conjMatrixKronE6 : conjMatrixKronE6.det = 1 := by decide +kernel
private lemma kronNegA2A3Fin6_mul_conj :
    kronNegA2A3Fin6 * conjMatrixKronE6 = conjMatrixKronE6 * companionE6Explicit := by
  decide +kernel
/-- Concrete Brieskorn–Thom–Sebastiani $E_6$ factorization:
`(-(Matrix.kroneckerMap (· * ·) (coxeterMonodromyA 2) (coxeterMonodromyA 3))).charpoly =
  coxeterMonodromyE6.charpoly`. -/
theorem thomSebastianiMonodromy_e6_factorization :
    (-(Matrix.kroneckerMap (· * ·) (coxeterMonodromyA 2) (coxeterMonodromyA 3))).charpoly =
      coxeterMonodromyE6.charpoly := by
  rw [← Matrix.charpoly_reindex finProdFinEquiv
    (-(Matrix.kroneckerMap (· * ·) (coxeterMonodromyA 2) (coxeterMonodromyA 3)))]
  change kronNegA2A3Fin6.charpoly = coxeterMonodromyE6.charpoly
  have hdetK : conjMatrixKronE6.det ≠ 0 := by rw [det_conjMatrixKronE6]; decide
  rw [Matrix.charpoly_eq_of_mul_eq_mul hdetK kronNegA2A3Fin6_mul_conj,
    charpoly_coxeterMonodromyE6, charpoly_companionE6, polyE6]
end ThomSebastianiFactorization
section NonVacuityWitnesses
/-- The standard alternating symplectic bilinear form on $\mathbb{Z}^2$ corresponding to
fiber dimension `1`: $\omega((a, b), (c, d)) = a d - b c$. -/
@[expose] def stdSymplecticFormFinTwo : LinearMap.BilinForm ℤ (Fin 2 → ℤ) :=
  (Matrix.of fun r c : Fin 2 ↦
    if r = 0 ∧ c = 1 then (1 : ℤ) else if r = 1 ∧ c = 0 then -1 else 0).toBilin'
/-- Explicit formula for `stdSymplecticFormFinTwo`. -/
@[simp] theorem stdSymplecticFormFinTwo_apply (x y : Fin 2 → ℤ) :
    stdSymplecticFormFinTwo x y = x 0 * y 1 - x 1 * y 0 := by
  rw [stdSymplecticFormFinTwo, Matrix.toBilin'_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]; simp; ring
/-- Odd-dimensional symplectic vanishing-cycle lattice witness on `Fin 2 → ℤ` in `fiberDim = 1`. -/
@[expose] def oddSymplecticLatticeWitness : VanishingCycleLattice ℤ (Fin 2 → ℤ) where
  fiberDim := 1
  form := stdSymplecticFormFinTwo
  form_symm_parity x y := by
    simp only [stdSymplecticFormFinTwo_apply, pow_one, neg_one_zsmul]; ring
  form_alt_of_odd _ x := by simp only [stdSymplecticFormFinTwo_apply]; ring
  vanishingCycles := {Pi.single 0 (1 : ℤ), Pi.single 1 (1 : ℤ)}
  self_intersection _ _ := by
    rw [ite_eq_right (by decide : ¬ Even (1 : ℕ)), stdSymplecticFormFinTwo_apply]; ring
/-- Even-dimensional non-vacuity witness (`A_2`, `D_4`, `E_6`): the three standard ADE lattices
have fiber dimension `2`, non-identity Coxeter monodromies, and exact orders `3`, `6`, `12`. -/
theorem evenADENonVacuityWitness :
    (milnorLatticeA 2).fiberDim = 2 ∧ (milnorLatticeD 4).fiberDim = 2 ∧
    milnorLatticeE6.fiberDim = 2 ∧
    (coxeterMonodromyA 2 ^ 3 = 1 ∧ coxeterMonodromyA 2 ≠ 1) ∧
    (coxeterMonodromyD 4 ^ 6 = 1 ∧ coxeterMonodromyD 4 ^ 2 ≠ 1 ∧ coxeterMonodromyD 4 ^ 3 ≠ 1) ∧
    (coxeterMonodromyE6 ^ 12 = 1 ∧ coxeterMonodromyE6 ^ 6 ≠ 1 ∧ coxeterMonodromyE6 ^ 4 ≠ 1) :=
  ⟨rfl, rfl, rfl, ⟨pow_coxeterMonodromyA (by decide), by decide +kernel⟩,
    ⟨pow_coxeterMonodromyD (by decide), by decide +kernel, by decide +kernel⟩,
    pow_coxeterMonodromyE6⟩
/-- Odd-dimensional symplectic witness (`fiberDim = 1`): on `oddSymplecticLatticeWitness`, the
Picard–Lefschetz transvections along $e_0, e_1$ satisfy $s_{e_0}^k \neq \mathrm{id}$ for all
$k \ne 0$ and the braid relation $s_{e_0} s_{e_1} s_{e_0} = s_{e_1} s_{e_0} s_{e_1}$. -/
theorem oddSymplecticWitness_transvection_infinite_order : (∀ k : ℕ, k ≠ 0 →
      picardLefschetzReflection oddSymplecticLatticeWitness
        (by simp [oddSymplecticLatticeWitness] :
          Pi.single (0 : Fin 2) (1 : ℤ) ∈ oddSymplecticLatticeWitness.vanishingCycles) ^ k ≠ 1) ∧
    (∀ x : Fin 2 → ℤ,
      let h₀ : Pi.single (0 : Fin 2) (1 : ℤ) ∈ oddSymplecticLatticeWitness.vanishingCycles := by
        simp [oddSymplecticLatticeWitness]
      let h₁ : Pi.single (1 : Fin 2) (1 : ℤ) ∈ oddSymplecticLatticeWitness.vanishingCycles := by
        simp [oddSymplecticLatticeWitness]
      picardLefschetzReflection oddSymplecticLatticeWitness h₀
          (picardLefschetzReflection oddSymplecticLatticeWitness h₁
            (picardLefschetzReflection oddSymplecticLatticeWitness h₀ x)) =
        picardLefschetzReflection oddSymplecticLatticeWitness h₁
          (picardLefschetzReflection oddSymplecticLatticeWitness h₀
            (picardLefschetzReflection oddSymplecticLatticeWitness h₁ x))) := by
  have h₀ : Pi.single (0 : Fin 2) (1 : ℤ) ∈ oddSymplecticLatticeWitness.vanishingCycles := by
    simp [oddSymplecticLatticeWitness]
  have h₁ : Pi.single (1 : Fin 2) (1 : ℤ) ∈ oddSymplecticLatticeWitness.vanishingCycles := by
    simp [oddSymplecticLatticeWitness]
  refine ⟨fun k hk hpow ↦ ?_, fun x ↦ picardLefschetzReflection_braid
    oddSymplecticLatticeWitness h₀ h₁ (Or.inl (by simp [oddSymplecticLatticeWitness])) x⟩
  have hval := LinearEquiv.congr_fun hpow (Pi.single (1 : Fin 2) (1 : ℤ))
  rw [picardLefschetzReflection_pow_of_odd oddSymplecticLatticeWitness ⟨0, rfl⟩ h₀ k
      (Pi.single (1 : Fin 2) (1 : ℤ)), FunLike.coe_one_eq_id, id_eq] at hval
  have h0coord := congrFun hval 0; simp [oddSymplecticLatticeWitness] at h0coord; omega
end NonVacuityWitnesses
end
end PaperLib.AlgebraicGeometry.PicardLefschetz
