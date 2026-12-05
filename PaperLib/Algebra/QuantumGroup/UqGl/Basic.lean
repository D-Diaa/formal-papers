/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.UqSl2.Generic
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.RingTheory.HopfAlgebra.Basic

import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.Tactic.Module

/-!
# Quantized Enveloping Algebra $U_q(\mathfrak{gl}_n)$ over Arbitrary Fields

Defines `QuantumGroup.UqGl F q n` over a field `F`, parameter `q : F`, and rank `n : ℕ` by
generators `D_j`, `D_j⁻¹`, `E_i`, `F_i` and Drinfeld–Jimbo/Serre relations, proves its universal
property and structural induction, constructs unconditional `Bialgebra` and `HopfAlgebra`
structures for every `q : F`, embeds root `U_q(sl₂)` subalgebras, constructs the standard
`n`-dimensional representation (`stdRep`), and proves centrality of the quantum determinant `prodD`.
-/

public section
open scoped TensorProduct
universe u v
namespace QuantumGroup
namespace UqGl

/-! ### 1. Generators, Cartan scalars, and presentation -/

section Cartan
variable {F : Type u} [Field F] {n : ℕ}
/-- The presentation generators of `UqGl F q n`. -/
inductive Gen (n : ℕ) : Type
  | d (j : Fin n) | dInv (j : Fin n) | e (i : Fin (n - 1)) | f (i : Fin (n - 1))
  deriving DecidableEq

/-- Scalar factor appearing in `D_j * E_i = cartanScale q j i • (E_i * D_j)`. -/
def cartanScale (q : F) (j : Fin n) (i : Fin (n - 1)) : F :=
  if (j : ℕ) = (i : ℕ) + 1 then q else if (j : ℕ) = (i : ℕ) then q⁻¹ else 1

/-- Definitional formula for `QuantumGroup.UqGl.cartanScale`. -/
theorem cartanScale_def (q : F) (j : Fin n) (i : Fin (n - 1)) : cartanScale q j i =
    if (j : ℕ) = (i : ℕ) + 1 then q else if (j : ℕ) = (i : ℕ) then q⁻¹ else 1 := (rfl)

/-- `cartanScale q (i + 1) i = q`. -/
@[simp] theorem cartanScale_succ (q : F) (i : Fin (n - 1)) :
    cartanScale q ⟨i.val + 1, by omega⟩ i = q := by simp [cartanScale]

/-- `cartanScale q i i = q⁻¹`. -/
@[simp] theorem cartanScale_self (q : F) (i : Fin (n - 1)) :
    cartanScale q ⟨i.val, by omega⟩ i = q⁻¹ := by simp [cartanScale]

/-- `cartanScale q j i = 1` when `j ≠ i` and `j ≠ i + 1`. -/
@[simp] theorem cartanScale_of_ne (q : F) {j : Fin n} {i : Fin (n - 1)}
    (h1 : (j : ℕ) ≠ i + 1) (h0 : (j : ℕ) ≠ i) : cartanScale q j i = 1 := by
  simp [cartanScale, h1, h0]

/-- Inverse scalar factor appearing in `D_j * F_i = cartanScaleInv q j i • (F_i * D_j)`. -/
def cartanScaleInv (q : F) (j : Fin n) (i : Fin (n - 1)) : F :=
  if (j : ℕ) = (i : ℕ) + 1 then q⁻¹ else if (j : ℕ) = (i : ℕ) then q else 1

/-- Definitional formula for `QuantumGroup.UqGl.cartanScaleInv`. -/
theorem cartanScaleInv_def (q : F) (j : Fin n) (i : Fin (n - 1)) : cartanScaleInv q j i =
    if (j : ℕ) = (i : ℕ) + 1 then q⁻¹ else if (j : ℕ) = (i : ℕ) then q else 1 := (rfl)

/-- `cartanScaleInv q (i + 1) i = q⁻¹`. -/
@[simp] theorem cartanScaleInv_succ (q : F) (i : Fin (n - 1)) :
    cartanScaleInv q ⟨i.val + 1, by omega⟩ i = q⁻¹ := by simp [cartanScaleInv]

/-- `cartanScaleInv q i i = q`. -/
@[simp] theorem cartanScaleInv_self (q : F) (i : Fin (n - 1)) :
    cartanScaleInv q ⟨i.val, by omega⟩ i = q := by simp [cartanScaleInv]

/-- `cartanScaleInv q j i = 1` when `j ≠ i` and `j ≠ i + 1`. -/
@[simp] theorem cartanScaleInv_of_ne (q : F) {j : Fin n} {i : Fin (n - 1)}
    (h1 : (j : ℕ) ≠ i + 1) (h0 : (j : ℕ) ≠ i) : cartanScaleInv q j i = 1 := by
  simp [cartanScaleInv, h1, h0]

/-- When `q ≠ 0`, `cartanScale` and `cartanScaleInv` are multiplicative inverses. -/
theorem cartanScale_mul_cartanScaleInv {q : F} (hq : q ≠ 0) (j : Fin n) (i : Fin (n - 1)) :
    cartanScale q j i * cartanScaleInv q j i = 1 := by
  rw [cartanScale_def, cartanScaleInv_def]; split_ifs <;> simp [hq]
end Cartan

section RelDef
open FreeAlgebra (ι)
/-- The defining Drinfeld–Jimbo and Serre relations for `U_q(glₙ)` over a field `F`. -/
inductive Rel {F : Type u} [Field F] (q : F) (n : ℕ) :
    FreeAlgebra F (Gen n) → FreeAlgebra F (Gen n) → Prop
  | d_mul_dInv (j : Fin n) : Rel q n (ι F (.d j) * ι F (.dInv j)) 1
  | dInv_mul_d (j : Fin n) : Rel q n (ι F (.dInv j) * ι F (.d j)) 1
  | d_comm (j j' : Fin n) : Rel q n (ι F (.d j) * ι F (.d j')) (ι F (.d j') * ι F (.d j))
  | d_mul_e (j : Fin n) (i : Fin (n - 1)) :
      Rel q n (ι F (.d j) * ι F (.e i)) ((cartanScale q j i) • (ι F (.e i) * ι F (.d j)))
  | d_mul_f (j : Fin n) (i : Fin (n - 1)) :
      Rel q n (ι F (.d j) * ι F (.f i)) ((cartanScaleInv q j i) • (ι F (.f i) * ι F (.d j)))
  | e_mul_f_same (i : Fin (n - 1)) : Rel q n (ι F (.e i) * ι F (.f i) - ι F (.f i) * ι F (.e i))
      ((q - q⁻¹)⁻¹ • (ι F (.d ⟨i.val + 1, by omega⟩) * ι F (.dInv ⟨i.val, by omega⟩) -
        ι F (.d ⟨i.val, by omega⟩) * ι F (.dInv ⟨i.val + 1, by omega⟩)))
  | e_mul_f_ne {i j : Fin (n - 1)} (hij : i ≠ j) :
      Rel q n (ι F (.e i) * ι F (.f j)) (ι F (.f j) * ι F (.e i))
  | e_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      Rel q n (ι F (.e i) * ι F (.e j)) (ι F (.e j) * ι F (.e i))
  | f_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      Rel q n (ι F (.f i) * ι F (.f j)) (ι F (.f j) * ι F (.f i))
  | e_serre {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) : Rel q n (ι F (.e i) *
      ι F (.e i) * ι F (.e j) - (q + q⁻¹) • (ι F (.e i) * ι F (.e j) * ι F (.e i)) +
      ι F (.e j) * (ι F (.e i) * ι F (.e i))) 0
  | f_serre {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) : Rel q n (ι F (.f i) *
      ι F (.f i) * ι F (.f j) - (q + q⁻¹) • (ι F (.f i) * ι F (.f j) * ι F (.f i)) +
      ι F (.f j) * (ι F (.f i) * ι F (.f i))) 0
end RelDef
end UqGl

/-- The quantized enveloping algebra `U_q(glₙ)` over a field `F`, parameter `q : F`, rank `n`. -/
@[expose] def UqGl (F : Type u) [Field F] (q : F) (n : ℕ) : Type u := RingQuot (UqGl.Rel q n)

namespace UqGl
/-- Ring structure on `UqGl F q n`. -/
instance instRing (F : Type u) [Field F] (q : F) (n : ℕ) : Ring (UqGl F q n) :=
  inferInstanceAs (Ring (RingQuot (Rel q n)))

/-- Inhabited instance on `UqGl F q n`. -/
instance instInhabited (F : Type u) [Field F] (q : F) (n : ℕ) : Inhabited (UqGl F q n) := ⟨0⟩

/-- `F`-algebra structure on `UqGl F q n`. -/
instance instAlgebra (F : Type u) [Field F] (q : F) (n : ℕ) : Algebra F (UqGl F q n) :=
  inferInstanceAs (Algebra F (RingQuot (Rel q n)))

section Presentation
variable {F : Type u} [Field F]
/-- The quotient `F`-algebra homomorphism from the free algebra to `UqGl F q n`. -/
def mkAlgHom (q : F) (n : ℕ) : FreeAlgebra F (Gen n) →ₐ[F] UqGl F q n :=
  RingQuot.mkAlgHom F (Rel q n)

/-- Definitional formula for `QuantumGroup.UqGl.mkAlgHom`. -/
theorem mkAlgHom_def (q : F) (n : ℕ) : mkAlgHom q n = RingQuot.mkAlgHom F (Rel q n) := (rfl)

/-- The image of a presentation generator in `UqGl F q n`. -/
def generator (q : F) {n : ℕ} (g : Gen n) : UqGl F q n := mkAlgHom q n (FreeAlgebra.ι F g)

/-- Definitional formula for `QuantumGroup.UqGl.generator`. -/
theorem generator_def (q : F) {n : ℕ} (g : Gen n) :
    generator q g = mkAlgHom q n (FreeAlgebra.ι F g) := (rfl)

/-- The quotient map sends each free generator to the corresponding generator of `UqGl F q n`. -/
@[simp] theorem mkAlgHom_ι (q : F) {n : ℕ} (g : Gen n) :
    mkAlgHom q n (FreeAlgebra.ι F g) = generator q g := (rfl)

/-- The quotient map from the free algebra onto `UqGl F q n` is surjective. -/
theorem mkAlgHom_surjective (q : F) (n : ℕ) : Function.Surjective (mkAlgHom q n) :=
  RingQuot.mkAlgHom_surjective F (Rel q n)

/-- The Cartan generator `D_j` of `UqGl F q n`. -/
def d (q : F) {n : ℕ} (j : Fin n) : UqGl F q n := generator q (.d j)

/-- Definitional formula for `QuantumGroup.UqGl.d`. -/
theorem d_def (q : F) {n : ℕ} (j : Fin n) : d q j = generator q (.d j) := (rfl)

/-- The inverse Cartan generator `D_j⁻¹` of `UqGl F q n`. -/
def dInv (q : F) {n : ℕ} (j : Fin n) : UqGl F q n := generator q (.dInv j)

/-- Definitional formula for `QuantumGroup.UqGl.dInv`. -/
theorem dInv_def (q : F) {n : ℕ} (j : Fin n) : dInv q j = generator q (.dInv j) := (rfl)

/-- The simple raising generator `E_i` of `UqGl F q n`. -/
def e (q : F) {n : ℕ} (i : Fin (n - 1)) : UqGl F q n := generator q (.e i)

/-- Definitional formula for `QuantumGroup.UqGl.e`. -/
theorem e_def (q : F) {n : ℕ} (i : Fin (n - 1)) : e q i = generator q (.e i) := (rfl)

/-- The simple lowering generator `F_i` of `UqGl F q n`. -/
def f (q : F) {n : ℕ} (i : Fin (n - 1)) : UqGl F q n := generator q (.f i)

/-- Definitional formula for `QuantumGroup.UqGl.f`. -/
theorem f_def (q : F) {n : ℕ} (i : Fin (n - 1)) : f q i = generator q (.f i) := (rfl)

/-- The root Cartan element `K_i = D_{i+1} D_i⁻¹` of `UqGl F q n`. -/
def k (q : F) {n : ℕ} (i : Fin (n - 1)) : UqGl F q n :=
  d q ⟨i.val + 1, by omega⟩ * dInv q ⟨i.val, by omega⟩

/-- Definitional formula for `QuantumGroup.UqGl.k`. -/
theorem k_def (q : F) {n : ℕ} (i : Fin (n - 1)) :
    k q i = d q ⟨i.val + 1, by omega⟩ * dInv q ⟨i.val, by omega⟩ := (rfl)

/-- The inverse root Cartan element `K_i⁻¹ = D_i D_{i+1}⁻¹` of `UqGl F q n`. -/
def kInv (q : F) {n : ℕ} (i : Fin (n - 1)) : UqGl F q n :=
  d q ⟨i.val, by omega⟩ * dInv q ⟨i.val + 1, by omega⟩

/-- Definitional formula for `QuantumGroup.UqGl.kInv`. -/
theorem kInv_def (q : F) {n : ℕ} (i : Fin (n - 1)) :
    kInv q i = d q ⟨i.val, by omega⟩ * dInv q ⟨i.val + 1, by omega⟩ := (rfl)

variable {q : F} {n : ℕ}
private theorem mkAlgHom_rel {a b : FreeAlgebra F (Gen n)} (h : Rel q n a b) :
    mkAlgHom q n a = mkAlgHom q n b := by rw [mkAlgHom_def]; exact RingQuot.mkAlgHom_rel F h

private theorem comm_inv_right {A : Type*} [Monoid A] {a b bi : A}
    (h : a * b = b * a) (h1 : b * bi = 1) (h2 : bi * b = 1) : a * bi = bi * a := by
  calc a * bi = bi * (b * a) * bi := by rw [← mul_assoc, h2, one_mul]
    _ = bi * a := by rw [← h, mul_assoc, mul_assoc, h1, mul_one]

private theorem mul_inv_of_mul_smul {R : Type*} [Ring R] [Algebra F R] {a ai x : R}
    (h1 : a * ai = 1) (h2 : ai * a = 1) {c : F} (h : a * x = c • (x * a)) :
    x * ai = c • (ai * x) := by
  calc x * ai = ai * (a * x) * ai := by rw [← mul_assoc, h2, one_mul]
    _ = c • (ai * x) := by rw [h, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, h1, mul_one]

/-- `D_j * D_j⁻¹ = 1`. -/
@[simp] theorem d_mul_dInv (j : Fin n) : d q j * dInv q j = 1 := by
  simpa only [map_mul, map_one, mkAlgHom_ι, ← d_def, ← dInv_def] using mkAlgHom_rel (.d_mul_dInv j)

/-- `D_j⁻¹ * D_j = 1`. -/
@[simp] theorem dInv_mul_d (j : Fin n) : dInv q j * d q j = 1 := by
  simpa only [map_mul, map_one, mkAlgHom_ι, ← dInv_def, ← d_def] using mkAlgHom_rel (.dInv_mul_d j)

/-- The generator `D_j` packaged as a unit with inverse `D_j⁻¹`. -/
def dUnit (q : F) {n : ℕ} (j : Fin n) : (UqGl F q n)ˣ :=
  ⟨d q j, dInv q j, d_mul_dInv j, dInv_mul_d j⟩

/-- Definitional formula for `QuantumGroup.UqGl.dUnit`. -/
theorem dUnit_def (q : F) {n : ℕ} (j : Fin n) :
    dUnit q j = ⟨d q j, dInv q j, d_mul_dInv j, dInv_mul_d j⟩ := (rfl)

/-- The underlying value of `dUnit q j` is `d q j`. -/
@[simp] theorem dUnit_val (j : Fin n) : (dUnit q j : UqGl F q n) = d q j := (rfl)

/-- The inverse of `dUnit q j` has underlying value `dInv q j`. -/
@[simp] theorem dUnit_inv (j : Fin n) : ((dUnit q j)⁻¹ : (UqGl F q n)ˣ) = dInv q j := (rfl)

/-- Left multiplication by `D_j` cancels left multiplication by `D_j⁻¹`. -/
@[simp] theorem d_mul_dInv_mul (j : Fin n) (x : UqGl F q n) : d q j * (dInv q j * x) = x :=
  Units.mul_inv_cancel_left (dUnit q j) x

/-- Left multiplication by `D_j⁻¹` cancels left multiplication by `D_j`. -/
@[simp] theorem dInv_mul_d_mul (j : Fin n) (x : UqGl F q n) : dInv q j * (d q j * x) = x :=
  Units.inv_mul_cancel_left (dUnit q j) x

/-- The Cartan generators pairwise commute: `D_j * D_{j'} = D_{j'} * D_j`. -/
theorem d_comm (j j' : Fin n) : d q j * d q j' = d q j' * d q j := by
  simpa only [map_mul, mkAlgHom_ι, ← d_def] using mkAlgHom_rel (.d_comm j j')

/-- `D_j` commutes with every `D_{j'}⁻¹`. -/
theorem d_mul_dInv_comm (j j' : Fin n) : d q j * dInv q j' = dInv q j' * d q j :=
  comm_inv_right (d_comm j j') (d_mul_dInv j') (dInv_mul_d j')

/-- The inverse Cartan generators pairwise commute: `D_j⁻¹ * D_{j'}⁻¹ = D_{j'}⁻¹ * D_j⁻¹`. -/
theorem dInv_comm (j j' : Fin n) : dInv q j * dInv q j' = dInv q j' * dInv q j :=
  (comm_inv_right (d_mul_dInv_comm j j').symm (d_mul_dInv j) (dInv_mul_d j)).symm

/-- Defining commutation relation `D_j * E_i = cartanScale q j i • (E_i * D_j)`. -/
theorem d_mul_e (j : Fin n) (i : Fin (n - 1)) :
    d q j * e q i = cartanScale q j i • (e q i * d q j) := by
  simpa only [map_mul, map_smul, mkAlgHom_ι, ← d_def, ← e_def] using mkAlgHom_rel (.d_mul_e j i)

/-- Defining commutation relation `D_j * F_i = cartanScaleInv q j i • (F_i * D_j)`. -/
theorem d_mul_f (j : Fin n) (i : Fin (n - 1)) :
    d q j * f q i = cartanScaleInv q j i • (f q i * d q j) := by
  simpa only [map_mul, map_smul, mkAlgHom_ι, ← d_def, ← f_def] using mkAlgHom_rel (.d_mul_f j i)

/-- At `q = 0`, every raising generator `E_i` vanishes. -/
@[simp] theorem e_zero (i : Fin (n - 1)) : e (0 : F) i = 0 := by
  have h := d_mul_e (q := (0 : F)) ⟨i.val, by omega⟩ i
  rw [← dInv_mul_d_mul ⟨i.val, by omega⟩ (e (0 : F) i), h]; simp

/-- At `q = 0`, every lowering generator `F_i` vanishes. -/
@[simp] theorem f_zero (i : Fin (n - 1)) : f (0 : F) i = 0 := by
  have h := d_mul_f (q := (0 : F)) ⟨i.val + 1, by omega⟩ i
  rw [← dInv_mul_d_mul ⟨i.val + 1, by omega⟩ (f (0 : F) i), h]; simp

private theorem e_mul_dInv (j : Fin n) (i : Fin (n - 1)) :
    e q i * dInv q j = cartanScale q j i • (dInv q j * e q i) :=
  mul_inv_of_mul_smul (d_mul_dInv j) (dInv_mul_d j) (d_mul_e j i)

/-- Conjugation of `E_i` by `D_j`: `D_j * E_i * D_j⁻¹ = cartanScale q j i • E_i`. -/
theorem d_mul_e_mul_dInv (j : Fin n) (i : Fin (n - 1)) :
    d q j * e q i * dInv q j = cartanScale q j i • e q i := by
  rw [d_mul_e, smul_mul_assoc, mul_assoc, d_mul_dInv, mul_one]

private theorem f_mul_dInv (j : Fin n) (i : Fin (n - 1)) :
    f q i * dInv q j = cartanScaleInv q j i • (dInv q j * f q i) :=
  mul_inv_of_mul_smul (d_mul_dInv j) (dInv_mul_d j) (d_mul_f j i)

/-- Conjugation of `F_i` by `D_j`: `D_j * F_i * D_j⁻¹ = cartanScaleInv q j i • F_i`. -/
theorem d_mul_f_mul_dInv (j : Fin n) (i : Fin (n - 1)) :
    d q j * f q i * dInv q j = cartanScaleInv q j i • f q i := by
  rw [d_mul_f, smul_mul_assoc, mul_assoc, d_mul_dInv, mul_one]

/-- `K_i * K_i⁻¹ = 1`. -/
@[simp] theorem k_mul_kInv (i : Fin (n - 1)) : k q i * kInv q i = 1 := by
  rw [k_def, kInv_def, mul_assoc, dInv_mul_d_mul, d_mul_dInv]

/-- `K_i⁻¹ * K_i = 1`. -/
@[simp] theorem kInv_mul_k (i : Fin (n - 1)) : kInv q i * k q i = 1 := by
  rw [k_def, kInv_def, mul_assoc, dInv_mul_d_mul, d_mul_dInv]

private theorem d_comm_k (j : Fin n) (i : Fin (n - 1)) : Commute (d q j) (k q i) :=
  k_def q i ▸ Commute.mul_right (d_comm j _) (d_mul_dInv_comm j _)

private theorem d_comm_kInv (j : Fin n) (i : Fin (n - 1)) : Commute (d q j) (kInv q i) :=
  kInv_def q i ▸ Commute.mul_right (d_comm j _) (d_mul_dInv_comm j _)

private theorem dInv_comm_k (j : Fin n) (i : Fin (n - 1)) : Commute (dInv q j) (k q i) :=
  k_def q i ▸ Commute.mul_right (d_mul_dInv_comm _ j).symm (dInv_comm j _)

private theorem dInv_comm_kInv (j : Fin n) (i : Fin (n - 1)) : Commute (dInv q j) (kInv q i) :=
  kInv_def q i ▸ Commute.mul_right (d_mul_dInv_comm _ j).symm (dInv_comm j _)

/-- `K_i` and `K_j` commute. -/
theorem k_comm (i j : Fin (n - 1)) : Commute (k q i) (k q j) :=
  k_def q i ▸ Commute.mul_left (d_comm_k _ j) (dInv_comm_k _ j)

/-- `K_i` and `K_j⁻¹` commute. -/
theorem k_mul_kInv_comm (i j : Fin (n - 1)) : Commute (k q i) (kInv q j) :=
  comm_inv_right (k_comm i j).eq (k_mul_kInv j) (kInv_mul_k j)

/-- `K_i⁻¹` and `K_j⁻¹` commute. -/
theorem kInv_comm (i j : Fin (n - 1)) : Commute (kInv q i) (kInv q j) :=
  (comm_inv_right (k_mul_kInv_comm i j).eq.symm (k_mul_kInv i) (kInv_mul_k i)).symm

private theorem dInv_mul_e (j : Fin n) (i : Fin (n - 1)) :
    dInv q j * e q i = cartanScaleInv q j i • (e q i * dInv q j) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [cartanScaleInv]
  · rw [← one_smul F (dInv q j * e q i), ← cartanScale_mul_cartanScaleInv hq j i, mul_comm,
      mul_smul, ← e_mul_dInv j i]

private theorem dInv_mul_f (j : Fin n) (i : Fin (n - 1)) :
    dInv q j * f q i = cartanScale q j i • (f q i * dInv q j) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [cartanScale]
  · rw [← one_smul F (dInv q j * f q i), ← cartanScale_mul_cartanScaleInv hq j i, mul_smul,
      ← f_mul_dInv j i]

private theorem k_mul_e_gen (i j : Fin (n - 1)) : k q i * e q j =
    (cartanScaleInv q ⟨i.val, by omega⟩ j * cartanScale q ⟨i.val + 1, by omega⟩ j) •
      (e q j * k q i) := by
  rw [k_def, mul_assoc, dInv_mul_e, mul_smul_comm, ← mul_assoc, d_mul_e, smul_mul_assoc,
    smul_smul, mul_assoc, ← k_def]

private theorem k_mul_f_gen (i j : Fin (n - 1)) : k q i * f q j =
    (cartanScale q ⟨i.val, by omega⟩ j * cartanScaleInv q ⟨i.val + 1, by omega⟩ j) •
      (f q j * k q i) := by
  rw [k_def, mul_assoc, dInv_mul_f, mul_smul_comm, ← mul_assoc, d_mul_f, smul_mul_assoc,
    smul_smul, mul_assoc, ← k_def]

/-- `K_i * E_i = q ^ 2 • (E_i * K_i)`. -/
theorem k_mul_e (i : Fin (n - 1)) : k q i * e q i = q ^ 2 • (e q i * k q i) := by
  rw [k_mul_e_gen, cartanScaleInv_self, cartanScale_succ, sq]

/-- For adjacent indices `|i - j| = 1`, `K_i * E_j = q⁻¹ • (E_j * K_i)`. -/
theorem k_mul_e_of_adj {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    k q i * e q j = q⁻¹ • (e q j * k q i) := by
  rw [k_mul_e_gen, cartanScale_def, cartanScaleInv_def]; dsimp only
  rcases h with h | h <;> (split_ifs <;> first | omega | simp)

/-- For non-adjacent indices `|i - j| ≥ 2`, `K_i * E_j = E_j * K_i`. -/
theorem k_mul_e_of_dist {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    k q i * e q j = e q j * k q i := by
  rw [k_mul_e_gen, cartanScale_def, cartanScaleInv_def]; dsimp only
  rcases h with h | h <;> (split_ifs <;> first | omega | simp)

/-- `K_i * F_i = q⁻¹ ^ 2 • (F_i * K_i)`. -/
theorem k_mul_f (i : Fin (n - 1)) : k q i * f q i = q⁻¹ ^ 2 • (f q i * k q i) := by
  rw [k_mul_f_gen, cartanScale_self, cartanScaleInv_succ, sq]

/-- For adjacent indices `|i - j| = 1`, `K_i * F_j = q • (F_j * K_i)`. -/
theorem k_mul_f_of_adj {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    k q i * f q j = q • (f q j * k q i) := by
  rw [k_mul_f_gen, cartanScale_def, cartanScaleInv_def]; dsimp only
  rcases h with h | h <;> (split_ifs <;> first | omega | simp)

/-- For non-adjacent indices `|i - j| ≥ 2`, `K_i * F_j = F_j * K_i`. -/
theorem k_mul_f_of_dist {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    k q i * f q j = f q j * k q i := by
  rw [k_mul_f_gen, cartanScale_def, cartanScaleInv_def]; dsimp only
  rcases h with h | h <;> (split_ifs <;> first | omega | simp)

/-- `E_i * K_i⁻¹ = q ^ 2 • (K_i⁻¹ * E_i)`. -/
theorem e_mul_kInv (i : Fin (n - 1)) : e q i * kInv q i = q ^ 2 • (kInv q i * e q i) :=
  mul_inv_of_mul_smul (k_mul_kInv i) (kInv_mul_k i) (k_mul_e i)

/-- For adjacent indices `|i - j| = 1`, `E_j * K_i⁻¹ = q⁻¹ • (K_i⁻¹ * E_j)`. -/
theorem e_mul_kInv_of_adj {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    e q j * kInv q i = q⁻¹ • (kInv q i * e q j) :=
  mul_inv_of_mul_smul (k_mul_kInv i) (kInv_mul_k i) (k_mul_e_of_adj h)

/-- `K_i⁻¹ * E_i = q⁻¹ ^ 2 • (E_i * K_i⁻¹)`. -/
theorem kInv_mul_e (i : Fin (n - 1)) : kInv q i * e q i = q⁻¹ ^ 2 • (e q i * kInv q i) := by
  rcases eq_or_ne q 0 with rfl | hq <;> [simp; (rw [e_mul_kInv, smul_smul]; simp [hq])]

/-- For non-adjacent indices `|i - j| ≥ 2`, `K_i⁻¹ * E_j = E_j * K_i⁻¹`. -/
theorem kInv_mul_e_of_dist {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    kInv q i * e q j = e q j * kInv q i :=
  (comm_inv_right (k_mul_e_of_dist h).symm (k_mul_kInv i) (kInv_mul_k i)).symm

/-- `F_i * K_i⁻¹ = q⁻¹ ^ 2 • (K_i⁻¹ * F_i)`. -/
theorem f_mul_kInv (i : Fin (n - 1)) : f q i * kInv q i = q⁻¹ ^ 2 • (kInv q i * f q i) :=
  mul_inv_of_mul_smul (k_mul_kInv i) (kInv_mul_k i) (k_mul_f i)

/-- `K_i⁻¹ * F_i = q ^ 2 • (F_i * K_i⁻¹)`. -/
theorem kInv_mul_f (i : Fin (n - 1)) : kInv q i * f q i = q ^ 2 • (f q i * kInv q i) := by
  rcases eq_or_ne q 0 with rfl | hq <;> [simp; (rw [f_mul_kInv, smul_smul]; simp [hq])]

/-- For adjacent indices `|i - j| = 1`, `K_i⁻¹ * F_j = q⁻¹ • (F_j * K_i⁻¹)`. -/
theorem kInv_mul_f_of_adj {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    kInv q i * f q j = q⁻¹ • (f q j * kInv q i) := by
  rcases eq_or_ne q 0 with rfl | hq <;>
    [simp; (rw [mul_inv_of_mul_smul (k_mul_kInv i) (kInv_mul_k i) (k_mul_f_of_adj h),
      smul_smul, inv_mul_cancel₀ hq, one_smul])]

/-- For non-adjacent indices `|i - j| ≥ 2`, `K_i⁻¹ * F_j = F_j * K_i⁻¹`. -/
theorem kInv_mul_f_of_dist {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    kInv q i * f q j = f q j * kInv q i :=
  (comm_inv_right (k_mul_f_of_dist h).symm (k_mul_kInv i) (kInv_mul_k i)).symm

/-- Defining commutator relation `E_i * F_i - F_i * E_i = (q - q⁻¹)⁻¹ • (K_i - K_i⁻¹)`. -/
theorem e_mul_f_sub_f_mul_e (i : Fin (n - 1)) :
    e q i * f q i - f q i * e q i = (q - q⁻¹)⁻¹ • (k q i - kInv q i) := by
  simpa only [map_sub, map_mul, map_smul, mkAlgHom_ι, ← d_def, ← dInv_def, ← e_def, ← f_def,
    ← k_def, ← kInv_def] using mkAlgHom_rel (.e_mul_f_same i)

/-- Distinct simple raising and lowering generators commute: `E_i * F_j = F_j * E_i`. -/
theorem e_mul_f_of_ne {i j : Fin (n - 1)} (hij : i ≠ j) : e q i * f q j = f q j * e q i := by
  simpa only [map_mul, mkAlgHom_ι, ← e_def, ← f_def] using mkAlgHom_rel (.e_mul_f_ne hij)

/-- Non-adjacent simple raising generators commute: `E_i * E_j = E_j * E_i`. -/
theorem commute_e {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    e q i * e q j = e q j * e q i := by
  simpa only [map_mul, mkAlgHom_ι, ← e_def] using mkAlgHom_rel (.e_comm h)

/-- Non-adjacent simple lowering generators commute: `F_i * F_j = F_j * F_i`. -/
theorem commute_f {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    f q i * f q j = f q j * f q i := by
  simpa only [map_mul, mkAlgHom_ι, ← f_def] using mkAlgHom_rel (.f_comm h)

/-- Cubic Serre relation for adjacent simple raising generators. -/
theorem e_serre {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    e q i * e q i * e q j - (q + q⁻¹) • (e q i * e q j * e q i) + e q j * (e q i * e q i) = 0 := by
  simpa only [map_add, map_sub, map_mul, map_smul, map_zero, mkAlgHom_ι, ← e_def] using
    mkAlgHom_rel (.e_serre h)

/-- Cubic Serre relation for adjacent simple lowering generators. -/
theorem f_serre {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    f q i * f q i * f q j - (q + q⁻¹) • (f q i * f q j * f q i) + f q j * (f q i * f q i) = 0 := by
  simpa only [map_add, map_sub, map_mul, map_smul, map_zero, mkAlgHom_ι, ← f_def] using
    mkAlgHom_rel (.f_serre h)
end Presentation

/-! ### 2. Universal property and structural induction -/

section UniversalProperty
variable {F : Type u} [Field F] {q : F} {n : ℕ} {A : Type v} [Ring A] [Algebra F A]
/-- Universal property of `UqGl F q n`: target maps satisfying the defining relations induce
an `F`-algebra homomorphism `UqGl F q n →ₐ[F] A`. -/
def lift (fD fDInv : Fin n → A) (fE fF : Fin (n - 1) → A)
    (hd1 : ∀ j, fD j * fDInv j = 1) (hd2 : ∀ j, fDInv j * fD j = 1)
    (hdComm : ∀ j j', fD j * fD j' = fD j' * fD j)
    (hde : ∀ j i, fD j * fE i = cartanScale q j i • (fE i * fD j))
    (hdf : ∀ j i, fD j * fF i = cartanScaleInv q j i • (fF i * fD j))
    (hefSame : ∀ i, fE i * fF i - fF i * fE i = (q - q⁻¹)⁻¹ •
      (fD ⟨i.val + 1, by omega⟩ * fDInv ⟨i.val, by omega⟩ -
        fD ⟨i.val, by omega⟩ * fDInv ⟨i.val + 1, by omega⟩))
    (hefNe : ∀ i j : Fin (n - 1), i ≠ j → fE i * fF j = fF j * fE i)
    (heComm : ∀ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → fE i * fE j = fE j * fE i)
    (hfComm : ∀ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → fF i * fF j = fF j * fF i)
    (heSerre : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      fE i * fE i * fE j - (q + q⁻¹) • (fE i * fE j * fE i) + fE j * (fE i * fE i) = 0)
    (hfSerre : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      fF i * fF i * fF j - (q + q⁻¹) • (fF i * fF j * fF i) + fF j * (fF i * fF i) = 0) :
    UqGl F q n →ₐ[F] A :=
  RingQuot.liftAlgHom F ⟨FreeAlgebra.lift F
    (fun g ↦ match g with | .d j => fD j | .dInv j => fDInv j | .e i => fE i | .f i => fF i),
    by
      rintro a b (h | h | h | h | h | h | h | h | h | h | h) <;>
        simp only [map_mul, map_one, map_sub, map_add, map_smul, map_zero, FreeAlgebra.lift_ι_apply]
      exacts [hd1 _, hd2 _, hdComm _ _, hde _ _, hdf _ _, hefSame _, hefNe _ _ ‹_›,
        heComm _ _ ‹_›, hfComm _ _ ‹_›, heSerre _ _ ‹_›, hfSerre _ _ ‹_›]⟩

section LiftAPI
variable {D I : Fin n → A} {E G : Fin (n - 1) → A}
  {h1 : ∀ j, D j * I j = 1} {h2 : ∀ j, I j * D j = 1} {hc : ∀ j j', D j * D j' = D j' * D j}
  {de : ∀ j i, D j * E i = cartanScale q j i • (E i * D j)}
  {df : ∀ j i, D j * G i = cartanScaleInv q j i • (G i * D j)}
  {ef : ∀ i, E i * G i - G i * E i = (q - q⁻¹)⁻¹ •
    (D ⟨i.val + 1, by omega⟩ * I ⟨i.val, by omega⟩ -
      D ⟨i.val, by omega⟩ * I ⟨i.val + 1, by omega⟩)}
  {ne : ∀ i j : Fin (n - 1), i ≠ j → E i * G j = G j * E i}
  {ec : ∀ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → E i * E j = E j * E i}
  {fc : ∀ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → G i * G j = G j * G i}
  {es : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
    E i * E i * E j - (q + q⁻¹) • (E i * E j * E i) + E j * (E i * E i) = 0}
  {fs : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
    G i * G i * G j - (q + q⁻¹) • (G i * G j * G i) + G j * (G i * G i) = 0}
/-- Definitional formula for `QuantumGroup.UqGl.lift`. -/
theorem lift_def : ∀ hrel, lift (q := q) D I E G h1 h2 hc de df ef ne ec fc es fs =
    RingQuot.liftAlgHom F ⟨FreeAlgebra.lift F (fun g ↦ match g with
      | .d j => D j | .dInv j => I j | .e i => E i | .f i => G i), hrel⟩ := fun _ ↦ (rfl)

/-- Evaluating `lift` on quotient images via `FreeAlgebra.lift`. -/
theorem lift_mkAlgHom (a : FreeAlgebra F (Gen n)) :
    lift (q := q) D I E G h1 h2 hc de df ef ne ec fc es fs (mkAlgHom q n a) = FreeAlgebra.lift F
      (fun g ↦ match g with | .d j => D j | .dInv j => I j | .e i => E i | .f i => G i) a :=
  RingQuot.liftAlgHom_mkAlgHom_apply F _ _ a

/-- Evaluating `lift` on each presentation generator. -/
@[simp] theorem lift_generator (g : Gen n) :
    lift (q := q) D I E G h1 h2 hc de df ef ne ec fc es fs (generator q g) = match g with
      | .d j => D j | .dInv j => I j | .e i => E i | .f i => G i := by
  rw [generator_def, lift_mkAlgHom, FreeAlgebra.lift_ι_apply]

/-- `lift` sends `d q j` to `fD j`. -/
@[simp] theorem lift_d (j : Fin n) :
    lift (q := q) D I E G h1 h2 hc de df ef ne ec fc es fs (d q j) = D j := by
  rw [d_def, lift_generator]

/-- `lift` sends `dInv q j` to `fDInv j`. -/
@[simp] theorem lift_dInv (j : Fin n) :
    lift (q := q) D I E G h1 h2 hc de df ef ne ec fc es fs (dInv q j) = I j := by
  rw [dInv_def, lift_generator]

/-- `lift` sends `e q i` to `fE i`. -/
@[simp] theorem lift_e (i : Fin (n - 1)) :
    lift (q := q) D I E G h1 h2 hc de df ef ne ec fc es fs (e q i) = E i := by
  rw [e_def, lift_generator]

/-- `lift` sends `f q i` to `fF i`. -/
@[simp] theorem lift_f (i : Fin (n - 1)) :
    lift (q := q) D I E G h1 h2 hc de df ef ne ec fc es fs (f q i) = G i := by
  rw [f_def, lift_generator]

/-- `lift` sends `k q i` to `fD (i + 1) * fDInv i`. -/
@[simp] theorem lift_k (i : Fin (n - 1)) :
    lift (q := q) D I E G h1 h2 hc de df ef ne ec fc es fs (k q i) =
      D ⟨i.val + 1, by omega⟩ * I ⟨i.val, by omega⟩ := by rw [k_def, map_mul, lift_d, lift_dInv]

/-- `lift` sends `kInv q i` to `fD i * fDInv (i + 1)`. -/
@[simp] theorem lift_kInv (i : Fin (n - 1)) :
    lift (q := q) D I E G h1 h2 hc de df ef ne ec fc es fs (kInv q i) =
      D ⟨i.val, by omega⟩ * I ⟨i.val + 1, by omega⟩ := by rw [kInv_def, map_mul, lift_d, lift_dInv]
end LiftAPI

/-- The presentation generators generate `UqGl F q n` as an `F`-algebra. -/
theorem adjoin_range_generator (q : F) (n : ℕ) :
    Algebra.adjoin F (Set.range (generator q (n := n))) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift, show FreeAlgebra.lift F
    (generator q (n := n)) = mkAlgHom q n from FreeAlgebra.hom_ext (funext fun _ ↦ by simp),
    AlgHom.range_eq_top]; exact mkAlgHom_surjective q n

/-- Structural induction on `UqGl F q n`. -/
@[elab_as_elim]
theorem induction {C : UqGl F q n → Prop} (algebraMap : ∀ c, C (algebraMap F (UqGl F q n) c))
    (generator : ∀ g, C (generator q g)) (mul : ∀ a b, C a → C b → C (a * b))
    (add : ∀ a b, C a → C b → C (a + b)) (a : UqGl F q n) : C a :=
  Algebra.adjoin_induction (R := F) (s := Set.range (UqGl.generator q (n := n)))
    (p := fun x _ ↦ C x)
    (hx := adjoin_range_generator q n ▸ Algebra.mem_top)
    (mem := fun _ ⟨g, hg⟩ ↦ hg ▸ generator g)
    (algebraMap := algebraMap)
    (add := fun _ _ _ _ ha hb ↦ add _ _ ha hb)
    (mul := fun _ _ _ _ ha hb ↦ mul _ _ ha hb)

/-- Two `F`-algebra homomorphisms out of `UqGl F q n` agreeing on `d`, `e`, and `f` are equal. -/
@[ext high]
theorem hom_ext {G H : UqGl F q n →ₐ[F] A} (hd : ∀ j, G (d q j) = H (d q j))
    (he : ∀ i, G (e q i) = H (e q i)) (hf : ∀ i, G (f q i) = H (f q i)) : G = H := by
  have hdInv (j : Fin n) : G (dInv q j) = H (dInv q j) :=
    left_inv_eq_right_inv (a := H (d q j)) (by rw [← hd j, ← map_mul, dInv_mul_d, map_one])
      (by rw [← map_mul, d_mul_dInv, map_one])
  refine AlgHom.ext fun a ↦ UqGl.induction (fun c ↦ by simp) (fun g ↦ by cases g <;>
    simp only [← d_def, ← dInv_def, ← e_def, ← f_def, hd, hdInv, he, hf])
    (fun _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ ha hb ↦ by simp [ha, hb]) a

/-- An element of `UqGl F q n` commuting with `d`, `e`, and `f` is central. -/
theorem commute_of_commute_generators {z : UqGl F q n} (hd : ∀ j, Commute (d q j) z)
    (he : ∀ i, Commute (e q i) z) (hf : ∀ i, Commute (f q i) z) (a : UqGl F q n) :
    Commute a z := by
  have hdInv (j : Fin n) : Commute (dInv q j) z := by
    rw [← dUnit_inv]; exact Commute.units_inv_left (by rw [dUnit_val]; exact hd j)
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (R := F)
    (s := Set.range (generator q (n := n)))
    (adjoin_range_generator q n ▸ Algebra.mem_top) ?_).symm
  rintro _ ⟨g, rfl⟩; cases g <;> simp only [← d_def, ← dInv_def, ← e_def, ← f_def,
    (hd _).symm, (hdInv _).symm, (he _).symm, (hf _).symm]
end UniversalProperty


/-! ### 3. Unconditional bialgebra and Hopf algebra structure -/

section Hopf
variable {F : Type u} [Field F] (q : F) (n : ℕ)
private def serre {A : Type*} [Ring A] [Algebra F A] (q : F) (x y : A) : A :=
  x * x * y - (q + q⁻¹) • (x * y * x) + y * (x * x)

private theorem serre_coprod_left {A : Type*} [Ring A] [Algebra F A] {q : F} (hq : q ≠ 0)
    {x y kx ky : A} (hs : serre q x y = 0) (hkk : kx * ky = ky * kx)
    (hkxx : kx * x = q ^ 2 • (x * kx)) (hkxy : kx * y = q⁻¹ • (y * kx))
    (hkyx : ky * x = q⁻¹ • (x * ky)) :
    serre q (x ⊗ₜ[F] 1 + kx ⊗ₜ[F] x) (y ⊗ₜ[F] 1 + ky ⊗ₜ[F] y) = 0 := by
  have hz : ∀ {w z : A} (c : F), w = c • z → c = 0 → w = 0 := fun _ h hc ↦ by rw [h, hc, zero_smul]
  have q21 : q ^ 2 * q⁻¹ = q := by rw [sq, mul_assoc, mul_inv_cancel₀ hq, mul_one]
  have q12 : q⁻¹ * q ^ 2 = q := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  have h1 : x * kx * y + kx * x * y - (q + q⁻¹) • (x * y * kx + kx * y * x) +
      y * (x * kx + kx * x) = 0 := by
    rw [show x * kx * y = q⁻¹ • (x * y * kx) by rw [mul_assoc, hkxy, mul_smul_comm, mul_assoc],
      show kx * x * y = q • (x * y * kx) by
        rw [hkxx, smul_mul_assoc, mul_assoc, hkxy, mul_smul_comm, smul_smul, mul_assoc, q21],
      show kx * y * x = q • (y * x * kx) by
        rw [hkxy, smul_mul_assoc, mul_assoc, hkxx, mul_smul_comm, smul_smul, mul_assoc, q12],
      hkxx, mul_add, mul_smul_comm]; simp only [mul_assoc]
    have h1eq : q⁻¹ • (x * (y * kx)) + q • (x * (y * kx)) -
        (q + q⁻¹) • (x * (y * kx) + q • (y * (x * kx))) +
        (y * (x * kx) + q ^ 2 • (y * (x * kx))) =
        (q⁻¹ + q - (q + q⁻¹)) • (x * (y * kx)) +
        (-((q + q⁻¹) * q) + 1 + q ^ 2) • (y * (x * kx)) := by module
    rw [h1eq, show q⁻¹ + q - (q + q⁻¹) = 0 by ring,
      show -((q + q⁻¹) * q) + 1 + q ^ 2 = 0 by rw [add_mul, inv_mul_cancel₀ hq]; ring,
      zero_smul, zero_smul, add_zero]
  have h2 : x * x * ky - (q + q⁻¹) • (x * ky * x) + ky * (x * x) = 0 := by
    rw [mul_assoc x ky, hkyx, mul_smul_comm, ← mul_assoc ky x, hkyx, smul_mul_assoc,
      mul_assoc x ky, hkyx, mul_smul_comm]; simp only [mul_assoc, smul_smul]
    exact hz (1 - (q + q⁻¹) * q⁻¹ + q⁻¹ * q⁻¹) (by module)
      (by rw [add_mul, mul_inv_cancel₀ hq]; ring)
  have h3 : kx * kx * y - (q + q⁻¹) • (kx * y * kx) + y * (kx * kx) = 0 := by
    rw [mul_assoc kx kx, hkxy, mul_smul_comm, ← mul_assoc kx y, hkxy, smul_mul_assoc]
    simp only [mul_assoc, smul_smul]
    exact hz (q⁻¹ * q⁻¹ - (q + q⁻¹) * q⁻¹ + 1) (by module)
      (by rw [add_mul, mul_inv_cancel₀ hq]; ring)
  have h4a : x * kx * ky + kx * x * ky - (q + q⁻¹) • (kx * ky * x) = 0 := by
    rw [hkxx, smul_mul_assoc, mul_assoc kx ky, hkyx, mul_smul_comm, ← mul_assoc kx x, hkxx,
      smul_mul_assoc]; simp only [mul_assoc, smul_smul, q12]
    exact hz (1 + q ^ 2 - (q + q⁻¹) * q) (by module) (by rw [add_mul, inv_mul_cancel₀ hq]; ring)
  have h4b : -((q + q⁻¹) • (x * ky * kx)) + ky * (x * kx) + ky * (kx * x) = 0 := by
    have e1 : x * ky * kx = x * (kx * ky) := by rw [mul_assoc, hkk]
    rw [e1,
      show ky * (x * kx) = q⁻¹ • (x * (kx * ky)) by rw [← mul_assoc, hkyx, smul_mul_assoc, e1],
      show ky * (kx * x) = q • (x * (kx * ky)) by rw [← mul_assoc, ← hkk, mul_assoc, hkyx,
        mul_smul_comm, ← mul_assoc, hkxx, smul_mul_assoc, smul_smul, q12, mul_assoc]]
    exact hz (-(q + q⁻¹) + q⁻¹ + q) (by module) (by ring)
  have h0a := congrArg (· ⊗ₜ[F] (1 : A)) hs
  have h0b := congrArg ((ky * (kx * kx)) ⊗ₜ[F] ·) hs
  have t1 := congrArg (· ⊗ₜ[F] x) h1; have t2 := congrArg (· ⊗ₜ[F] y) h2
  have t3 := congrArg (· ⊗ₜ[F] (x * x)) h3; have t4a := congrArg (· ⊗ₜ[F] (x * y)) h4a
  have t4b := congrArg (· ⊗ₜ[F] (y * x)) h4b
  simp only [serre, mul_add, TensorProduct.add_tmul, TensorProduct.sub_tmul,
    ← TensorProduct.smul_tmul', TensorProduct.zero_tmul, TensorProduct.tmul_add,
    TensorProduct.tmul_sub, TensorProduct.tmul_smul, TensorProduct.tmul_zero,
    TensorProduct.neg_tmul] at h0a h0b t1 t2 t3 t4a t4b
  symm; rw [show (0 : A ⊗[F] A) = 0 + 0 + 0 + 0 + 0 + 0 + 0 by simp]
  nth_rw 1 [← h0a]; nth_rw 1 [← h0b]; nth_rw 1 [← t1]; nth_rw 1 [← t2]
  nth_rw 1 [← t3]; nth_rw 1 [← t4a]; nth_rw 1 [← t4b]
  simp only [serre, add_mul, mul_add, smul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, show kx * kx * ky = ky * (kx * kx) by rw [mul_assoc, hkk, ← mul_assoc, hkk, mul_assoc],
    show kx * ky * kx = ky * (kx * kx) by rw [hkk, mul_assoc]]; abel

private theorem serre_coprod_right {A : Type*} [Ring A] [Algebra F A] {q : F} (hq : q ≠ 0)
    {x y kx ky : A} (hs : serre q x y = 0) (hkk : kx * ky = ky * kx)
    (hkxx : kx * x = q ^ 2 • (x * kx)) (hkxy : kx * y = q⁻¹ • (y * kx))
    (hkyx : ky * x = q⁻¹ • (x * ky)) :
    serre q (x ⊗ₜ[F] kx + 1 ⊗ₜ[F] x) (y ⊗ₜ[F] ky + 1 ⊗ₜ[F] y) = 0 := by
  let σ := Algebra.TensorProduct.comm F A A
  simpa only [serre, σ, map_add, map_sub, map_mul, map_smul, map_zero,
    Algebra.TensorProduct.comm_tmul, add_comm ((1 : A) ⊗ₜ[F] x), add_comm ((1 : A) ⊗ₜ[F] y)]
    using congrArg σ (serre_coprod_left hq hs hkk hkxx hkxy hkyx)

private theorem comul_ef_same_rel (i : Fin (n - 1)) :
    (e q i ⊗ₜ[F] 1 + k q i ⊗ₜ[F] e q i) * (f q i ⊗ₜ[F] kInv q i + 1 ⊗ₜ[F] f q i) -
      (f q i ⊗ₜ[F] kInv q i + 1 ⊗ₜ[F] f q i) * (e q i ⊗ₜ[F] 1 + k q i ⊗ₜ[F] e q i) =
    (q - q⁻¹)⁻¹ • (k q i ⊗ₜ[F] k q i - kInv q i ⊗ₜ[F] kInv q i) := by
  by_cases hq : q = 0; · subst hq; simp
  simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [k_mul_f, e_mul_kInv]; simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hq), one_smul]
  calc _ = (e q i * f q i - f q i * e q i) ⊗ₜ[F] kInv q i +
          k q i ⊗ₜ[F] (e q i * f q i - f q i * e q i) := by
        simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel
    _ = _ := by rw [e_mul_f_sub_f_mul_e]; simp only [← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, TensorProduct.sub_tmul, TensorProduct.tmul_sub, smul_sub]; module

private theorem comul_ef_ne_rel {i j : Fin (n - 1)} (hij : i ≠ j) :
    (e q i ⊗ₜ[F] 1 + k q i ⊗ₜ[F] e q i) * (f q j ⊗ₜ[F] kInv q j + 1 ⊗ₜ[F] f q j) =
      (f q j ⊗ₜ[F] kInv q j + 1 ⊗ₜ[F] f q j) * (e q i ⊗ₜ[F] 1 + k q i ⊗ₜ[F] e q i) := by
  by_cases hq : q = 0; · subst hq; simp
  simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    e_mul_f_of_ne hij]
  have hkfe : (k q i * f q j) ⊗ₜ[F] (e q i * kInv q j) =
      (f q j * k q i) ⊗ₜ[F] (kInv q j * e q i) := by
    rcases show ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) ∨ ((i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i)
        by have : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h); omega with h | h
    · rw [k_mul_f_of_adj h, e_mul_kInv_of_adj h.symm, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, smul_smul, mul_inv_cancel₀ hq, one_smul]
    · rw [k_mul_f_of_dist h, (kInv_mul_e_of_dist h.symm).symm]
  rw [hkfe]; abel

/-- The coproduct on `UqGl F q n`, defined unconditionally for every `q : F`. -/
def comul : UqGl F q n →ₐ[F] UqGl F q n ⊗[F] UqGl F q n :=
  lift (q := q) (fun j ↦ d q j ⊗ₜ[F] d q j) (fun j ↦ dInv q j ⊗ₜ[F] dInv q j)
    (fun i ↦ e q i ⊗ₜ[F] 1 + k q i ⊗ₜ[F] e q i) (fun i ↦ f q i ⊗ₜ[F] kInv q i + 1 ⊗ₜ[F] f q i)
    (fun _ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def])
    (fun _ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def])
    (fun j j' ↦ by simp only [Algebra.TensorProduct.tmul_mul_tmul, d_comm j j'])
    (fun j i ↦ by simp [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, d_mul_e,
      (d_comm_k j i).eq, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add])
    (fun j i ↦ by simp [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, d_mul_f,
      (d_comm_kInv j i).eq, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add])
    (fun i ↦ by simpa only [Algebra.TensorProduct.tmul_mul_tmul, ← k_def, ← kInv_def] using
      comul_ef_same_rel q n i)
    (fun _ _ hij ↦ comul_ef_ne_rel q n hij)
    (fun i j h ↦ by simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, commute_e h, k_mul_e_of_dist h, k_mul_e_of_dist h.symm, (k_comm i j).eq]; abel)
    (fun i j h ↦ by simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, commute_f h, kInv_mul_f_of_dist h, kInv_mul_f_of_dist h.symm,
      (kInv_comm i j).eq]; abel)
    (fun _ _ h ↦ by
      by_cases hq : q = 0
      · subst hq; simp
      · exact serre_coprod_left hq (e_serre h) (k_comm _ _).eq (k_mul_e _) (k_mul_e_of_adj h)
          (k_mul_e_of_adj h.symm))
    (fun _ _ h ↦ by
      by_cases hq : q = 0
      · subst hq; simp
      · exact serre_coprod_right hq (f_serre h) (kInv_comm _ _).eq (kInv_mul_f _)
          (kInv_mul_f_of_adj h) (kInv_mul_f_of_adj h.symm))

/-- Definitional formula for `QuantumGroup.UqGl.comul`. -/
theorem comul_def : ∀ hd1 hd2 hdComm hde hdf hefSame hefNe heComm hfComm heSerre hfSerre,
      comul q n = lift (q := q) (fun j ↦ d q j ⊗ₜ[F] d q j) (fun j ↦ dInv q j ⊗ₜ[F] dInv q j)
        (fun i ↦ e q i ⊗ₜ[F] 1 + k q i ⊗ₜ[F] e q i)
        (fun i ↦ f q i ⊗ₜ[F] kInv q i + 1 ⊗ₜ[F] f q i)
        hd1 hd2 hdComm hde hdf hefSame hefNe heComm hfComm heSerre hfSerre :=
  fun _ _ _ _ _ _ _ _ _ _ _ ↦ (rfl)

private theorem comul_gen (g : Gen n) : comul q n (generator q g) = match g with
    | .d j => d q j ⊗ₜ[F] d q j | .dInv j => dInv q j ⊗ₜ[F] dInv q j
    | .e i => e q i ⊗ₜ[F] 1 + k q i ⊗ₜ[F] e q i | .f i => f q i ⊗ₜ[F] kInv q i + 1 ⊗ₜ[F] f q i :=
  by change (RingQuot.liftAlgHom F _) (RingQuot.mkAlgHom F _ (FreeAlgebra.ι F g)) = _
     rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- The counit of `UqGl F q n`, defined unconditionally for every `q : F`. -/
def counit : UqGl F q n →ₐ[F] F :=
  lift (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ mul_one 1) (fun _ ↦ mul_one 1)
    (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- Definitional formula for `QuantumGroup.UqGl.counit`. -/
theorem counit_def : ∀ hd1 hd2 hdComm hde hdf hefSame hefNe heComm hfComm heSerre hfSerre,
      counit q n = lift (q := q) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
        hd1 hd2 hdComm hde hdf hefSame hefNe heComm hfComm heSerre hfSerre :=
  fun _ _ _ _ _ _ _ _ _ _ _ ↦ (rfl)

private theorem counit_gen (g : Gen n) : counit q n (generator q g) =
    match g with | .d _ => 1 | .dInv _ => 1 | .e _ => 0 | .f _ => 0 := by
  change (RingQuot.liftAlgHom F _) (RingQuot.mkAlgHom F _ (FreeAlgebra.ι F g)) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- Unconditional bialgebra structure on `UqGl F q n` for every field `F`, `q : F`, `n : ℕ`. -/
noncomputable instance instBialgebra : Bialgebra F (UqGl F q n) :=
  Bialgebra.ofAlgHom (comul q n) (counit q n)
    (by apply hom_ext <;> intro <;> simp [d_def, dInv_def, e_def, f_def, k_def, kInv_def,
      comul_gen, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_add,
      TensorProduct.add_tmul, add_assoc, Algebra.TensorProduct.one_def])
    (by apply hom_ext <;> intro <;> simp [d_def, dInv_def, e_def, f_def, k_def,
      comul_gen, counit_gen])
    (by apply hom_ext <;> intro <;> simp [d_def, dInv_def, e_def, f_def, kInv_def,
      comul_gen, counit_gen])

/-- The constructed coproduct agrees with `Coalgebra.comul`. -/
@[simp] theorem comul_apply (x : UqGl F q n) : comul q n x = Coalgebra.comul x := (rfl)

/-- The constructed counit agrees with `Coalgebra.counit`. -/
@[simp] theorem counit_apply (x : UqGl F q n) : counit q n x = Coalgebra.counit x := (rfl)

/-- The coproduct of `d q j`. -/
@[simp] theorem comul_d (j : Fin n) : Coalgebra.comul (R := F) (d q j) = d q j ⊗ₜ[F] d q j :=
  (d_def q j).symm ▸ comul_gen q n (.d j)

/-- The coproduct of `dInv q j`. -/
@[simp] theorem comul_dInv (j : Fin n) :
    Coalgebra.comul (R := F) (dInv q j) = dInv q j ⊗ₜ[F] dInv q j :=
  (dInv_def q j).symm ▸ comul_gen q n (.dInv j)

/-- The coproduct of `e q i`. -/
@[simp] theorem comul_e (i : Fin (n - 1)) :
    Coalgebra.comul (R := F) (e q i) = e q i ⊗ₜ[F] 1 + k q i ⊗ₜ[F] e q i :=
  (e_def q i).symm ▸ comul_gen q n (.e i)

/-- The coproduct of `f q i`. -/
@[simp] theorem comul_f (i : Fin (n - 1)) :
    Coalgebra.comul (R := F) (f q i) = f q i ⊗ₜ[F] kInv q i + 1 ⊗ₜ[F] f q i :=
  (f_def q i).symm ▸ comul_gen q n (.f i)

/-- The root Cartan element `k q i` is group-like. -/
@[simp] theorem comul_k (i : Fin (n - 1)) :
    Coalgebra.comul (R := F) (k q i) = k q i ⊗ₜ[F] k q i := by
  change comul q n (k q i) = k q i ⊗ₜ[F] k q i
  rw [k_def, map_mul, comul_apply, comul_apply, comul_d, comul_dInv,
    Algebra.TensorProduct.tmul_mul_tmul]

/-- The inverse root Cartan element `kInv q i` is group-like. -/
@[simp] theorem comul_kInv (i : Fin (n - 1)) :
    Coalgebra.comul (R := F) (kInv q i) = kInv q i ⊗ₜ[F] kInv q i := by
  change comul q n (kInv q i) = kInv q i ⊗ₜ[F] kInv q i
  rw [kInv_def, map_mul, comul_apply, comul_apply, comul_d, comul_dInv,
    Algebra.TensorProduct.tmul_mul_tmul]

/-- The counit sends `d q j` to `1`. -/
@[simp] theorem counit_d (j : Fin n) : Coalgebra.counit (R := F) (d q j) = 1 :=
  (d_def q j).symm ▸ counit_gen q n (.d j)

/-- The counit sends `dInv q j` to `1`. -/
@[simp] theorem counit_dInv (j : Fin n) : Coalgebra.counit (R := F) (dInv q j) = 1 :=
  (dInv_def q j).symm ▸ counit_gen q n (.dInv j)

/-- The counit vanishes on `e q i`. -/
@[simp] theorem counit_e (i : Fin (n - 1)) : Coalgebra.counit (R := F) (e q i) = 0 :=
  (e_def q i).symm ▸ counit_gen q n (.e i)

/-- The counit vanishes on `f q i`. -/
@[simp] theorem counit_f (i : Fin (n - 1)) : Coalgebra.counit (R := F) (f q i) = 0 :=
  (f_def q i).symm ▸ counit_gen q n (.f i)

/-- The counit sends `k q i` to `1`. -/
@[simp] theorem counit_k (i : Fin (n - 1)) : Coalgebra.counit (R := F) (k q i) = 1 := by
  change counit q n (k q i) = 1
  rw [k_def, map_mul, counit_apply, counit_apply, counit_d, counit_dInv, mul_one]

/-- The counit sends `kInv q i` to `1`. -/
@[simp] theorem counit_kInv (i : Fin (n - 1)) : Coalgebra.counit (R := F) (kInv q i) = 1 := by
  change counit q n (kInv q i) = 1
  rw [kInv_def, map_mul, counit_apply, counit_apply, counit_d, counit_dInv, mul_one]

private theorem antipode_ef_same_rel (i : Fin (n - 1)) :
    MulOpposite.op (-(kInv q i * e q i)) * MulOpposite.op (-(f q i * k q i)) -
      MulOpposite.op (-(f q i * k q i)) * MulOpposite.op (-(kInv q i * e q i)) =
    (q - q⁻¹)⁻¹ • (MulOpposite.op (dInv q ⟨i.val + 1, by omega⟩) *
        MulOpposite.op (d q ⟨i.val, by omega⟩) -
      MulOpposite.op (dInv q ⟨i.val, by omega⟩) * MulOpposite.op (d q ⟨i.val + 1, by omega⟩)) := by
  apply MulOpposite.unop_injective; by_cases hq : q = 0; · subst hq; simp
  simp only [MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_op,
    MulOpposite.unop_smul, neg_mul_neg]
  rw [show kInv q i * e q i * (f q i * k q i) = e q i * f q i by
    rw [kInv_mul_e, smul_mul_assoc, mul_assoc, ← mul_assoc (kInv q i), kInv_mul_f,
      smul_mul_assoc, mul_smul_comm, smul_smul]; simp [mul_assoc, hq]]
  simp only [mul_assoc, ← mul_assoc (k q i), k_mul_kInv, one_mul]
  rw [← neg_sub, e_mul_f_sub_f_mul_e, ← smul_neg, neg_sub, k_def, kInv_def,
    d_mul_dInv_comm ⟨i.val, by omega⟩, d_mul_dInv_comm ⟨i.val + 1, by omega⟩]

private theorem antipode_ef_ne_rel {i j : Fin (n - 1)} (hij : i ≠ j) :
    MulOpposite.op (-(kInv q i * e q i)) * MulOpposite.op (-(f q j * k q j)) =
      MulOpposite.op (-(f q j * k q j)) * MulOpposite.op (-(kInv q i * e q i)) := by
  apply MulOpposite.unop_injective
  simp only [MulOpposite.unop_mul, MulOpposite.unop_op, neg_mul_neg]; symm
  calc kInv q i * e q i * (f q j * k q j) = kInv q i * f q j * (e q i * k q j) := by
        rw [mul_assoc (kInv q i), ← mul_assoc (e q i), e_mul_f_of_ne hij, mul_assoc, ← mul_assoc]
    _ = f q j * kInv q i * (k q j * e q i) := by
        rcases show ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) ∨ ((i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i)
            by have : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h); omega with h | h
        · rw [kInv_mul_f_of_adj h, k_mul_e_of_adj h.symm, smul_mul_assoc, mul_smul_comm]
        · rw [kInv_mul_f_of_dist h, k_mul_e_of_dist h.symm]
    _ = f q j * k q j * (kInv q i * e q i) := by
        simp only [mul_assoc]; rw [← mul_assoc (kInv q i), ← (k_mul_kInv_comm j i).eq]
        simp only [mul_assoc]

private theorem serre_antipode_left {A : Type*} [Ring A] [Algebra F A] {q : F} (hq : q ≠ 0)
    {x y kx ky : A} (hs : serre q x y = 0) (hkk : kx * ky = ky * kx)
    (hxkx : x * kx = q ^ 2 • (kx * x)) (hxky : x * ky = q⁻¹ • (ky * x))
    (hykx : y * kx = q⁻¹ • (kx * y)) : serre q (-(kx * x)) (-(ky * y)) = 0 := by
  have q1 : q ^ 2 * (q⁻¹ * q⁻¹) = 1 := by field_simp
  have q2 : q⁻¹ * (q⁻¹ * q ^ 2) = 1 := by field_simp
  have q3 : q⁻¹ * (q ^ 2 * q⁻¹) = 1 := by field_simp
  have ht1 : ky * (y * (kx * (x * (kx * x)))) = kx * (kx * (ky * (y * (x * x)))) := by
    rw [← mul_assoc x kx, hxkx]; simp only [mul_assoc, smul_mul_assoc, mul_smul_comm]
    rw [← mul_assoc y kx, hykx]; simp only [mul_assoc, smul_mul_assoc, mul_smul_comm]
    rw [← mul_assoc y kx, hykx]; simp only [mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, q1,
      one_smul, ← mul_assoc ky kx, ← hkk, mul_assoc]
  have ht2 : kx * (x * (ky * (y * (kx * x)))) = kx * (kx * (ky * (x * (y * x)))) := by
    rw [← mul_assoc y kx, hykx]; simp only [mul_assoc, smul_mul_assoc, mul_smul_comm]
    rw [← mul_assoc x ky, hxky]; simp only [mul_assoc, smul_mul_assoc, mul_smul_comm]
    rw [← mul_assoc x kx, hxkx]; simp only [mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, q2,
      one_smul, ← mul_assoc ky kx, ← hkk, mul_assoc]
  have ht3 : kx * (x * (kx * (x * (ky * y)))) = kx * (kx * (ky * (x * (x * y)))) := by
    rw [← mul_assoc x ky, hxky]; simp only [mul_assoc, smul_mul_assoc, mul_smul_comm]
    rw [← mul_assoc x kx, hxkx]; simp only [mul_assoc, smul_mul_assoc, mul_smul_comm]
    rw [← mul_assoc x ky, hxky]; simp only [mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, q3,
      one_smul]
  simp only [serre, mul_neg, neg_mul, neg_neg, mul_assoc]; rw [ht1, ht2, ht3]
  have hserre : -(kx * (kx * (ky * (x * (x * y))))) -
      (q + q⁻¹) • -(kx * (kx * (ky * (x * (y * x))))) +
      -(kx * (kx * (ky * (y * (x * x))))) =
      -(kx * (kx * (ky * serre q x y))) := by
    simp only [serre, mul_add, mul_sub, mul_smul_comm, smul_neg, mul_assoc]; abel
  rw [hserre, hs]; simp

private theorem antipode_e_serre_rel {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    serre q (MulOpposite.op (-(kInv q i * e q i)))
      (MulOpposite.op (-(kInv q j * e q j))) = 0 := by
  apply MulOpposite.unop_injective; by_cases hq : q = 0; · subst hq; simp [serre]
  simp only [serre, MulOpposite.unop_add, MulOpposite.unop_sub, MulOpposite.unop_mul,
    MulOpposite.unop_smul, MulOpposite.unop_op, MulOpposite.unop_zero, mul_assoc]
  rw [← serre_antipode_left hq (e_serre h) (kInv_comm i j).eq (e_mul_kInv i)
    (e_mul_kInv_of_adj h.symm) (e_mul_kInv_of_adj h)]
  simp only [serre, mul_assoc]; abel

private theorem antipode_f_serre_rel {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    serre q (MulOpposite.op (-(f q i * k q i))) (MulOpposite.op (-(f q j * k q j))) = 0 := by
  by_cases hq : q = 0; · subst hq; apply MulOpposite.unop_injective; simp [serre]
  have hs : serre q⁻¹ (MulOpposite.op (f q i)) (MulOpposite.op (f q j)) = 0 := by
    apply MulOpposite.unop_injective
    simp only [serre, MulOpposite.unop_add, MulOpposite.unop_sub, MulOpposite.unop_mul,
      MulOpposite.unop_smul, MulOpposite.unop_op, MulOpposite.unop_zero, inv_inv, add_comm q⁻¹ q,
      mul_assoc]; rw [← f_serre (q := q) h]; simp only [mul_assoc]; abel
  simpa only [serre, inv_inv, add_comm q⁻¹ q, MulOpposite.op_neg, MulOpposite.op_mul] using
    serre_antipode_left (inv_ne_zero hq) hs (by simp [← MulOpposite.op_mul, (k_comm j i).eq])
      (by simp [← MulOpposite.op_mul, ← MulOpposite.op_smul, inv_pow, k_mul_f])
      (by simp [← MulOpposite.op_mul, ← MulOpposite.op_smul, k_mul_f_of_adj h.symm])
      (by simp [← MulOpposite.op_mul, ← MulOpposite.op_smul, k_mul_f_of_adj h])

/-- The antipode on `UqGl F q n` as an `F`-algebra map into `(UqGl F q n)ᵐᵒᵖ`,
defined unconditionally for every `q : F`. -/
def antipodeOp : UqGl F q n →ₐ[F] (UqGl F q n)ᵐᵒᵖ :=
  lift (q := q) (fun j ↦ MulOpposite.op (dInv q j)) (fun j ↦ MulOpposite.op (d q j))
    (fun i ↦ MulOpposite.op (-(kInv q i * e q i))) (fun i ↦ MulOpposite.op (-(f q i * k q i)))
    (fun j ↦ MulOpposite.unop_injective <| by simp)
    (fun j ↦ MulOpposite.unop_injective <| by simp)
    (fun j j' ↦ MulOpposite.unop_injective <| by simp [dInv_comm])
    (fun j i ↦ MulOpposite.unop_injective <| by
      simp only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_smul, neg_mul,
        mul_neg, mul_assoc, e_mul_dInv, mul_smul_comm, smul_neg]
      rw [← mul_assoc (kInv q i), (dInv_comm_kInv j i).symm.eq, mul_assoc])
    (fun j i ↦ MulOpposite.unop_injective <| by
      simp only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_smul, neg_mul,
        mul_neg, mul_assoc, (dInv_comm_k j i).symm.eq]
      rw [← mul_assoc (f q i), f_mul_dInv, smul_mul_assoc, smul_neg, mul_assoc])
    (antipode_ef_same_rel q n) (fun _ _ hij ↦ antipode_ef_ne_rel q n hij)
    (fun i j h ↦ MulOpposite.unop_injective <| by
      simp only [MulOpposite.unop_mul, MulOpposite.unop_op, neg_mul_neg, mul_assoc]
      rw [← mul_assoc (e q j), ← kInv_mul_e_of_dist h, mul_assoc (kInv q i), commute_e h.symm,
        ← mul_assoc (kInv q j), (kInv_comm j i).eq, mul_assoc (kInv q i),
        ← mul_assoc (kInv q j), kInv_mul_e_of_dist h.symm, mul_assoc])
    (fun i j h ↦ MulOpposite.unop_injective <| by
      simp only [MulOpposite.unop_mul, MulOpposite.unop_op, neg_mul_neg, mul_assoc]
      rw [← mul_assoc (k q j), k_mul_f_of_dist h.symm, mul_assoc (f q i), ← mul_assoc (f q j),
        commute_f h.symm, (k_comm j i).eq, mul_assoc (f q i), ← mul_assoc (f q j),
        ← k_mul_f_of_dist h, mul_assoc])
    (fun _ _ h ↦ antipode_e_serre_rel q n h) (fun _ _ h ↦ antipode_f_serre_rel q n h)

/-- Definitional formula for `QuantumGroup.UqGl.antipodeOp`. -/
theorem antipodeOp_def : ∀ hd1 hd2 hdComm hde hdf hefSame hefNe heComm hfComm heSerre hfSerre,
      antipodeOp q n = lift (q := q) (fun j ↦ MulOpposite.op (dInv q j))
        (fun j ↦ MulOpposite.op (d q j)) (fun i ↦ MulOpposite.op (-(kInv q i * e q i)))
        (fun i ↦ MulOpposite.op (-(f q i * k q i)))
        hd1 hd2 hdComm hde hdf hefSame hefNe heComm hfComm heSerre hfSerre :=
  fun _ _ _ _ _ _ _ _ _ _ _ ↦ (rfl)

private theorem antipodeOp_gen (g : Gen n) : antipodeOp q n (generator q g) = match g with
    | .d j => MulOpposite.op (dInv q j) | .dInv j => MulOpposite.op (d q j)
    | .e i => MulOpposite.op (-(kInv q i * e q i)) | .f i => MulOpposite.op (-(f q i * k q i)) :=
  by change (RingQuot.liftAlgHom F _) (RingQuot.mkAlgHom F _ (FreeAlgebra.ι F g)) = _
     rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- Unconditional Hopf algebra structure on `UqGl F q n` for every `F`, `q : F`, `n : ℕ`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra F (UqGl F q n) :=
  HopfAlgebra.ofAntipodeOfAdjoin (antipodeOp q n) (adjoin_range_generator q n)
    (by
      have hd (j : Fin n) : antipodeOp q n (d q j) = MulOpposite.op (dInv q j) :=
        (d_def q j).symm ▸ antipodeOp_gen q n (.d j)
      have hdInv (j : Fin n) : antipodeOp q n (dInv q j) = MulOpposite.op (d q j) :=
        (dInv_def q j).symm ▸ antipodeOp_gen q n (.dInv j)
      have he (i : Fin (n - 1)) : antipodeOp q n (e q i) = MulOpposite.op (-(kInv q i * e q i)) :=
        (e_def q i).symm ▸ antipodeOp_gen q n (.e i)
      have hf (i : Fin (n - 1)) : antipodeOp q n (f q i) = MulOpposite.op (-(f q i * k q i)) :=
        (f_def q i).symm ▸ antipodeOp_gen q n (.f i)
      have hk (i : Fin (n - 1)) : antipodeOp q n (k q i) = MulOpposite.op (kInv q i) := by
        rw [k_def, map_mul, hd, hdInv, ← MulOpposite.op_mul, kInv_def]
      rintro _ ⟨g, rfl⟩; cases g <;>
        simp [← d_def, ← dInv_def, ← e_def, ← f_def, hd, hdInv, he, hf, hk, mul_assoc])
    (by
      have hd (j : Fin n) : antipodeOp q n (d q j) = MulOpposite.op (dInv q j) :=
        (d_def q j).symm ▸ antipodeOp_gen q n (.d j)
      have hdInv (j : Fin n) : antipodeOp q n (dInv q j) = MulOpposite.op (d q j) :=
        (dInv_def q j).symm ▸ antipodeOp_gen q n (.dInv j)
      have he (i : Fin (n - 1)) : antipodeOp q n (e q i) = MulOpposite.op (-(kInv q i * e q i)) :=
        (e_def q i).symm ▸ antipodeOp_gen q n (.e i)
      have hf (i : Fin (n - 1)) : antipodeOp q n (f q i) = MulOpposite.op (-(f q i * k q i)) :=
        (f_def q i).symm ▸ antipodeOp_gen q n (.f i)
      have hkInv (i : Fin (n - 1)) : antipodeOp q n (kInv q i) = MulOpposite.op (k q i) := by
        rw [kInv_def, map_mul, hd, hdInv, ← MulOpposite.op_mul, k_def]
      rintro _ ⟨g, rfl⟩; cases g <;>
        simp [← d_def, ← dInv_def, ← e_def, ← f_def, hd, hdInv, he, hf, hkInv,
          ← mul_assoc (k q _)])

variable {q n}
/-- The opposite-valued antipode agrees with `MulOpposite.op (HopfAlgebra.antipode F x)`. -/
@[simp] theorem antipodeOp_apply (x : UqGl F q n) :
    antipodeOp q n x = MulOpposite.op (HopfAlgebra.antipode F x) := (rfl)

/-- The antipode sends `d q j` to `dInv q j`. -/
@[simp] theorem antipode_d (j : Fin n) : HopfAlgebra.antipode F (d q j) = dInv q j :=
  MulOpposite.op_injective <| (d_def q j).symm ▸ antipodeOp_gen q n (.d j)

/-- The antipode sends `dInv q j` to `d q j`. -/
@[simp] theorem antipode_dInv (j : Fin n) : HopfAlgebra.antipode F (dInv q j) = d q j :=
  MulOpposite.op_injective <| (dInv_def q j).symm ▸ antipodeOp_gen q n (.dInv j)

/-- The antipode of `e q i` is `-(kInv q i * e q i)`. -/
@[simp] theorem antipode_e (i : Fin (n - 1)) :
    HopfAlgebra.antipode F (e q i) = -(kInv q i * e q i) :=
  MulOpposite.op_injective <| (e_def q i).symm ▸ antipodeOp_gen q n (.e i)

/-- The antipode of `f q i` is `-(f q i * k q i)`. -/
@[simp] theorem antipode_f (i : Fin (n - 1)) :
    HopfAlgebra.antipode F (f q i) = -(f q i * k q i) :=
  MulOpposite.op_injective <| (f_def q i).symm ▸ antipodeOp_gen q n (.f i)

/-- The antipode sends `k q i` to `kInv q i`. -/
@[simp] theorem antipode_k (i : Fin (n - 1)) : HopfAlgebra.antipode F (k q i) = kInv q i :=
  MulOpposite.op_injective <| by rw [← antipodeOp_apply, k_def, map_mul, antipodeOp_apply,
    antipodeOp_apply, antipode_d, antipode_dInv, ← MulOpposite.op_mul, kInv_def]

/-- The antipode sends `kInv q i` to `k q i`. -/
@[simp] theorem antipode_kInv (i : Fin (n - 1)) : HopfAlgebra.antipode F (kInv q i) = k q i :=
  MulOpposite.op_injective <| by rw [← antipodeOp_apply, kInv_def, map_mul, antipodeOp_apply,
    antipodeOp_apply, antipode_d, antipode_dInv, ← MulOpposite.op_mul, k_def]
end Hopf

/-! ### 4. Root `U_q(sl₂)` embeddings -/

section RootEmbeddings
variable {F : Type u} [Field F] {q : F} {n : ℕ}
/-- Canonical embedding of the `i`-th root `UqSl2 F q` subalgebra into `UqGl F q n`. -/
def ofUqSl2 (i : Fin (n - 1)) : UqSl2 F q →ₐ[F] UqGl F q n :=
  UqSl2.lift (e q i) (f q i) (k q i) (kInv q i) (k_mul_kInv i) (kInv_mul_k i)
    (k_mul_e i) (k_mul_f i) (e_mul_f_sub_f_mul_e i)

/-- Definitional formula for `QuantumGroup.UqGl.ofUqSl2`. -/
theorem ofUqSl2_def (i : Fin (n - 1)) :
    ofUqSl2 (q := q) (n := n) i = UqSl2.lift (e q i) (f q i) (k q i) (kInv q i) (k_mul_kInv i)
      (kInv_mul_k i) (k_mul_e i) (k_mul_f i) (e_mul_f_sub_f_mul_e i) := (rfl)

/-- `ofUqSl2 i` sends `UqSl2.e q` to `e q i`. -/
@[simp] theorem ofUqSl2_e (i : Fin (n - 1)) : ofUqSl2 i (UqSl2.e q) = e q i := UqSl2.lift_e

/-- `ofUqSl2 i` sends `UqSl2.f q` to `f q i`. -/
@[simp] theorem ofUqSl2_f (i : Fin (n - 1)) : ofUqSl2 i (UqSl2.f q) = f q i := UqSl2.lift_f

/-- `ofUqSl2 i` sends `UqSl2.k q` to `k q i`. -/
@[simp] theorem ofUqSl2_k (i : Fin (n - 1)) : ofUqSl2 i (UqSl2.k q) = k q i := UqSl2.lift_k

/-- `ofUqSl2 i` sends `UqSl2.kInv q` to `kInv q i`. -/
@[simp] theorem ofUqSl2_kInv (i : Fin (n - 1)) : ofUqSl2 i (UqSl2.kInv q) = kInv q i :=
  UqSl2.lift_kInv

/-- `ofUqSl2 i` intertwines comultiplication unconditionally for all `q : F`. -/
theorem comul_ofUqSl2 (i : Fin (n - 1)) (x : UqSl2 F q) :
    Coalgebra.comul (R := F) (ofUqSl2 i x) =
      Algebra.TensorProduct.map (ofUqSl2 i) (ofUqSl2 i) (Coalgebra.comul (R := F) x) :=
  DFunLike.congr_fun (by apply UqSl2.hom_ext <;> simp :
    (Bialgebra.comulAlgHom F (UqGl F q n)).comp (ofUqSl2 i) =
      (Algebra.TensorProduct.map (ofUqSl2 i) (ofUqSl2 i)).comp
        (Bialgebra.comulAlgHom F (UqSl2 F q))) x

/-- `ofUqSl2 i` intertwines the counit unconditionally for all `q : F`. -/
theorem counit_ofUqSl2 (i : Fin (n - 1)) (x : UqSl2 F q) :
    Coalgebra.counit (R := F) (ofUqSl2 i x) = Coalgebra.counit (R := F) x :=
  DFunLike.congr_fun (by apply UqSl2.hom_ext <;> simp :
    (Bialgebra.counitAlgHom F (UqGl F q n)).comp (ofUqSl2 i) =
      Bialgebra.counitAlgHom F (UqSl2 F q)) x

/-- `ofUqSl2 i` intertwines the Hopf algebra antipode unconditionally for all `q : F`. -/
theorem antipode_ofUqSl2 (i : Fin (n - 1)) (x : UqSl2 F q) :
    HopfAlgebra.antipode F (ofUqSl2 i x) = ofUqSl2 i (HopfAlgebra.antipode F x) :=
  MulOpposite.op_injective <| DFunLike.congr_fun (by apply UqSl2.hom_ext <;> simp :
    (antipodeOp q n).comp (ofUqSl2 i) = ((ofUqSl2 i).op).comp (UqSl2.antipodeOp q)) x
end RootEmbeddings

/-! ### 5. Standard representation, central determinant, and nontriviality witness -/

section StdRepAndCenter
variable {F : Type u} [Field F]
private theorem ne_zero_of_sub_inv_ne_zero {q : F} (hq : q - q⁻¹ ≠ 0) : q ≠ 0 := by
  rintro rfl; simp at hq

private theorem single_ne_zero {n : ℕ} (r : Fin n) : (Pi.single r (1 : F) : Fin n → F) ≠ 0 := by
  intro h; have h' := congrFun h r; simp at h'

private def stdDiagEnd {n : ℕ} (c : Fin n → F) : Module.End F (Fin n → F) :=
  ⟨⟨fun v s ↦ c s * v s, fun _ _ ↦ funext fun _ ↦ mul_add _ _ _⟩,
    fun _ _ ↦ funext fun _ ↦ mul_left_comm _ _ _⟩

private def stdUnitEnd {n : ℕ} (a b : Fin n) : Module.End F (Fin n → F) :=
  ⟨⟨fun v s ↦ if s = a then v b else 0, fun _ _ ↦ funext fun s ↦ by dsimp; split_ifs <;> simp⟩,
    fun _ _ ↦ funext fun s ↦ by dsimp; split_ifs <;> simp⟩

private theorem stdDiagEnd_one {n : ℕ} : stdDiagEnd (fun _ : Fin n ↦ (1 : F)) = 1 :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ one_mul _

private theorem stdDiagEnd_mul {n : ℕ} (c₁ c₂ : Fin n → F) :
    stdDiagEnd c₁ * stdDiagEnd c₂ = stdDiagEnd (fun s ↦ c₁ s * c₂ s) :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ (mul_assoc _ _ _).symm

private theorem stdDiagEnd_sub {n : ℕ} (c₁ c₂ : Fin n → F) :
    stdDiagEnd c₁ - stdDiagEnd c₂ = stdDiagEnd (fun s ↦ c₁ s - c₂ s) :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ (sub_mul _ _ _).symm

private theorem smul_stdDiagEnd {n : ℕ} (r : F) (c : Fin n → F) :
    r • stdDiagEnd c = stdDiagEnd (fun s ↦ r * c s) :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ (mul_assoc _ _ _).symm

private theorem stdUnitEnd_mul {n : ℕ} (a b c d : Fin n) :
    stdUnitEnd (F := F) a b * stdUnitEnd c d = if b = c then stdUnitEnd a d else 0 :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ by
    simp only [mul_apply_eq_comp, stdUnitEnd, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> simp_all

private theorem stdDiagEnd_mul_stdUnitEnd {n : ℕ} (c : Fin n → F) (a b : Fin n) :
    stdDiagEnd c * stdUnitEnd a b = c a • stdUnitEnd a b :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ by
    simp only [mul_apply_eq_comp, stdDiagEnd, stdUnitEnd, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs with h <;> simp [h]

private theorem stdUnitEnd_mul_stdDiagEnd {n : ℕ} (a b : Fin n) (c : Fin n → F) :
    stdUnitEnd a b * stdDiagEnd c = c b • stdUnitEnd a b :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ by
    simp only [mul_apply_eq_comp, stdDiagEnd, stdUnitEnd, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> simp

private theorem stdUnitEnd_self {n : ℕ} (a : Fin n) :
    stdUnitEnd (F := F) a a = stdDiagEnd (fun s ↦ if s = a then 1 else 0) :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ by
    simp only [stdUnitEnd, stdDiagEnd, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h <;> simp [h]

/-- The standard `n`-dimensional vector representation of `UqGl F q n` on `Fin n → F` for
`q - q⁻¹ ≠ 0`. -/
def stdRep {q : F} {n : ℕ} (hq : q - q⁻¹ ≠ 0) : UqGl F q n →ₐ[F] Module.End F (Fin n → F) :=
  have hq0 := ne_zero_of_sub_inv_ne_zero hq
  lift (q := q) (fun j ↦ stdDiagEnd fun r ↦ if r = j then q else 1)
    (fun j ↦ stdDiagEnd fun r ↦ if r = j then q⁻¹ else 1)
    (fun i ↦ stdUnitEnd ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩)
    (fun i ↦ stdUnitEnd ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)
    (fun _ ↦ by rw [stdDiagEnd_mul, ← stdDiagEnd_one]; congr 1; funext _; split_ifs <;> simp [hq0])
    (fun _ ↦ by rw [stdDiagEnd_mul, ← stdDiagEnd_one]; congr 1; funext _; split_ifs <;> simp [hq0])
    (fun _ _ ↦ by rw [stdDiagEnd_mul, stdDiagEnd_mul]; congr 1; funext _; exact mul_comm _ _)
    (fun _ _ ↦ by
      rw [stdDiagEnd_mul_stdUnitEnd, stdUnitEnd_mul_stdDiagEnd, smul_smul, cartanScale_def]
      congr 1; simp only [Fin.ext_iff]; split_ifs <;> first | omega | simp [hq0])
    (fun _ _ ↦ by
      rw [stdDiagEnd_mul_stdUnitEnd, stdUnitEnd_mul_stdDiagEnd, smul_smul, cartanScaleInv_def]
      congr 1; simp only [Fin.ext_iff]; split_ifs <;> first | omega | simp [hq0])
    (fun _ ↦ by
      simp only [stdUnitEnd_mul, ↓reduceIte, stdUnitEnd_self, stdDiagEnd_mul, stdDiagEnd_sub,
        smul_stdDiagEnd]
      congr 1; funext _; simp only [Fin.ext_iff]; split_ifs
      · exact False.elim (by omega)
      · simp only [sub_zero, mul_one, one_mul]; exact (inv_mul_cancel₀ hq).symm
      · rw [zero_sub, mul_one, one_mul, ← neg_sub q q⁻¹, mul_neg, inv_mul_cancel₀ hq]
      · simp)
    (fun i j hij ↦ by
      have : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
      simp only [stdUnitEnd_mul, Fin.ext_iff]; split_ifs <;> first | omega | rfl)
    (fun _ _ h ↦ by simp only [stdUnitEnd_mul, Fin.ext_iff]; rcases h with h | h <;>
      split_ifs <;> first | omega | rfl)
    (fun _ _ h ↦ by simp only [stdUnitEnd_mul, Fin.ext_iff]; rcases h with h | h <;>
      split_ifs <;> first | omega | rfl)
    (fun _ _ h ↦ by
      simp only [stdUnitEnd_mul, Fin.ext_iff, ite_mul, mul_ite, mul_zero, zero_mul]
      rcases h with h | h <;> split_ifs <;> first | omega | simp)
    (fun _ _ h ↦ by
      simp only [stdUnitEnd_mul, Fin.ext_iff, ite_mul, mul_ite, mul_zero, zero_mul]
      rcases h with h | h <;> split_ifs <;> first | omega | simp)

/-- Definitional formula for `QuantumGroup.UqGl.stdRep`. -/
theorem stdRep_def {q : F} {n : ℕ} (hq : q - q⁻¹ ≠ 0) :
    ∀ hd1 hd2 hdComm hde hdf hefSame hefNe heComm hfComm heSerre hfSerre,
      stdRep (n := n) hq = lift (q := q)
        (fun j ↦ ⟨⟨fun v s ↦ (if s = j then q else 1) * v s,
          fun _ _ ↦ funext fun _ ↦ mul_add _ _ _⟩,
          fun _ _ ↦ funext fun _ ↦ mul_left_comm _ _ _⟩)
        (fun j ↦ ⟨⟨fun v s ↦ (if s = j then q⁻¹ else 1) * v s,
          fun _ _ ↦ funext fun _ ↦ mul_add _ _ _⟩,
          fun _ _ ↦ funext fun _ ↦ mul_left_comm _ _ _⟩)
        (fun i ↦ ⟨⟨fun v s ↦ if s = ⟨i.val + 1, by omega⟩ then v ⟨i.val, by omega⟩ else 0,
          fun _ _ ↦ funext fun _ ↦ by dsimp; split_ifs <;> simp⟩,
          fun _ _ ↦ funext fun _ ↦ by dsimp; split_ifs <;> simp⟩)
        (fun i ↦ ⟨⟨fun v s ↦ if s = ⟨i.val, by omega⟩ then v ⟨i.val + 1, by omega⟩ else 0,
          fun _ _ ↦ funext fun _ ↦ by dsimp; split_ifs <;> simp⟩,
          fun _ _ ↦ funext fun _ ↦ by dsimp; split_ifs <;> simp⟩)
        hd1 hd2 hdComm hde hdf hefSame hefNe heComm hfComm heSerre hfSerre :=
  fun _ _ _ _ _ _ _ _ _ _ _ ↦ (rfl)

section StdRepEval
variable {q : F} {n : ℕ} (hq : q - q⁻¹ ≠ 0)
private theorem stdRep_gen (g : Gen n) : stdRep hq (generator q g) = match g with
    | .d j => stdDiagEnd fun r ↦ if r = j then q else 1
    | .dInv j => stdDiagEnd fun r ↦ if r = j then q⁻¹ else 1
    | .e i => stdUnitEnd ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩
    | .f i => stdUnitEnd ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by
  change (RingQuot.liftAlgHom F _) (RingQuot.mkAlgHom F _ (FreeAlgebra.ι F g)) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- Coordinate evaluation of `d q j` in `stdRep`. -/
theorem stdRep_d_apply (j : Fin n) (v : Fin n → F) (r : Fin n) :
    stdRep hq (d q j) v r = (if r = j then q else 1) * v r := by rw [d_def, stdRep_gen]; rfl

/-- Coordinate evaluation of `dInv q j` in `stdRep`. -/
theorem stdRep_dInv_apply (j : Fin n) (v : Fin n → F) (r : Fin n) :
    stdRep hq (dInv q j) v r = (if r = j then q⁻¹ else 1) * v r := by
  rw [dInv_def, stdRep_gen]; rfl

/-- Coordinate evaluation of `e q i` in `stdRep`. -/
theorem stdRep_e_apply (i : Fin (n - 1)) (v : Fin n → F) (r : Fin n) :
    stdRep hq (e q i) v r = if (r : ℕ) = (i : ℕ) + 1 then v ⟨i.val, by omega⟩ else 0 := by
  rw [e_def, stdRep_gen]; simp [stdUnitEnd, Fin.ext_iff]

/-- Coordinate evaluation of `f q i` in `stdRep`. -/
theorem stdRep_f_apply (i : Fin (n - 1)) (v : Fin n → F) (r : Fin n) :
    stdRep hq (f q i) v r = if (r : ℕ) = (i : ℕ) then v ⟨i.val + 1, by omega⟩ else 0 := by
  rw [f_def, stdRep_gen]; simp [stdUnitEnd, Fin.ext_iff]

/-- Action of `d q j` on the standard basis vector `Pi.single r 1`. -/
@[simp] theorem stdRep_d_single (j r : Fin n) :
    stdRep hq (d q j) (Pi.single r 1) = (if r = j then q else 1) • Pi.single r 1 := funext fun s ↦
  by rw [stdRep_d_apply, Pi.smul_apply, smul_eq_mul]; by_cases hrs : s = r <;> simp [hrs, mul_comm]

/-- Action of `dInv q j` on the standard basis vector `Pi.single r 1`. -/
@[simp] theorem stdRep_dInv_single (j r : Fin n) :
    stdRep hq (dInv q j) (Pi.single r 1) = (if r = j then q⁻¹ else 1) • Pi.single r 1 :=
  funext fun s ↦ by
    rw [stdRep_dInv_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hrs : s = r <;> simp [hrs, mul_comm]

/-- Action of `e q i` on the standard basis vector `Pi.single r 1`. -/
@[simp] theorem stdRep_e_single (i : Fin (n - 1)) (r : Fin n) :
    stdRep hq (e q i) (Pi.single r 1) =
      if (r : ℕ) = (i : ℕ) then Pi.single ⟨i.val + 1, by omega⟩ 1 else 0 := funext fun _ ↦ by
  rw [stdRep_e_apply]; by_cases hr : (r : ℕ) = i <;> simp [hr, Pi.single_apply, Fin.ext_iff]

/-- Action of `f q i` on the standard basis vector `Pi.single r 1`. -/
@[simp] theorem stdRep_f_single (i : Fin (n - 1)) (r : Fin n) :
    stdRep hq (f q i) (Pi.single r 1) =
      if (r : ℕ) = (i : ℕ) + 1 then Pi.single ⟨i.val, by omega⟩ 1 else 0 := funext fun _ ↦ by
  rw [stdRep_f_apply]; by_cases hr : (r : ℕ) = i + 1 <;> simp [hr, Pi.single_apply, Fin.ext_iff]

/-- Action of `k q i` on the standard basis vector `Pi.single r 1`. -/
@[simp] theorem stdRep_k_single (i : Fin (n - 1)) (r : Fin n) :
    stdRep hq (k q i) (Pi.single r 1) = (if (r : ℕ) = (i : ℕ) + 1 then q
      else if (r : ℕ) = (i : ℕ) then q⁻¹ else 1) • Pi.single r 1 := by
  rw [k_def, map_mul, mul_apply_eq_comp, stdRep_dInv_single, map_smul, stdRep_d_single, smul_smul]
  congr 1; simp only [Fin.ext_iff]; split_ifs <;> first | omega | simp

/-- Action of `kInv q i` on the standard basis vector `Pi.single r 1`. -/
@[simp] theorem stdRep_kInv_single (i : Fin (n - 1)) (r : Fin n) :
    stdRep hq (kInv q i) (Pi.single r 1) = (if (r : ℕ) = (i : ℕ) + 1 then q⁻¹
      else if (r : ℕ) = (i : ℕ) then q else 1) • Pi.single r 1 := by
  rw [kInv_def, map_mul, mul_apply_eq_comp, stdRep_dInv_single, map_smul, stdRep_d_single,
    smul_smul]
  congr 1; simp only [Fin.ext_iff]; split_ifs <;> first | omega | simp

/-- For `n = 2`, the standard vector representation of `UqGl F q 2` restricts along `ofUqSl2 0`
to `UqSl2.stdRepTypeI hq`. -/
theorem stdRep_comp_ofUqSl2_two : (stdRep (n := 2) hq).comp (ofUqSl2 0) = UqSl2.stdRepTypeI hq := by
  apply UqSl2.hom_ext <;> (refine LinearMap.ext fun _ ↦ funext fun r ↦ ?_; fin_cases r <;>
    simp [stdRep_e_apply, stdRep_f_apply, stdRep_d_apply, stdRep_dInv_apply, mul_apply_eq_comp,
      k_def, UqSl2.stdRepTypeI_e_apply, UqSl2.stdRepTypeI_f_apply, UqSl2.stdRepTypeI_k_apply])
end StdRepEval

section CentralDeterminant
/-- The quantum determinant `∏ j : Fin n, D_j` in `UqGl F q n`. -/
def prodD (q : F) (n : ℕ) : UqGl F q n := ((List.finRange n).map (d q)).prod

/-- Definitional formula for `QuantumGroup.UqGl.prodD`. -/
theorem prodD_def (q : F) (n : ℕ) : prodD q n = ((List.finRange n).map (d q)).prod := (rfl)

/-- The inverse quantum determinant `∏ j : Fin n, D_j⁻¹` in `UqGl F q n`. -/
def prodDInv (q : F) (n : ℕ) : UqGl F q n := ((List.finRange n).map (dInv q)).prod

/-- Definitional formula for `QuantumGroup.UqGl.prodDInv`. -/
theorem prodDInv_def (q : F) (n : ℕ) :
    prodDInv q n = ((List.finRange n).map (dInv q)).prod := (rfl)

/-- At `n = 0`, `prodD q 0 = 1`. -/
@[simp] theorem prodD_zero (q : F) : prodD q 0 = 1 := by simp [prodD_def]

/-- At `n = 2`, `prodD q 2 = d q 0 * d q 1`. -/
theorem prodD_two (q : F) : prodD q 2 = d q 0 * d q 1 := by simp [prodD_def, List.finRange_succ]

private theorem list_prod_mul_inv {n : ℕ} {q : F} (l : List (Fin n)) (f g : Fin n → UqGl F q n)
    (hc : ∀ a b, Commute (f a) (g b)) (hi : ∀ a, f a * g a = 1) :
    (l.map f).prod * (l.map g).prod = 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hcm : Commute (t.map f).prod (g a) := Commute.list_prod_left _ _ fun x hx ↦ by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx; exact hc b a
    calc f a * (t.map f).prod * (g a * (t.map g).prod)
        = f a * ((t.map f).prod * g a) * (t.map g).prod := by simp only [mul_assoc]
      _ = (f a * g a) * ((t.map f).prod * (t.map g).prod) := by rw [hcm.eq]; simp only [mul_assoc]
      _ = 1 := by rw [hi a, ih, one_mul]

/-- `prodD q n * prodDInv q n = 1`. -/
@[simp] theorem prodD_mul_prodDInv (q : F) (n : ℕ) : prodD q n * prodDInv q n = 1 :=
  list_prod_mul_inv (List.finRange n) (d q) (dInv q) d_mul_dInv_comm d_mul_dInv

/-- `prodDInv q n * prodD q n = 1`. -/
@[simp] theorem prodDInv_mul_prodD (q : F) (n : ℕ) : prodDInv q n * prodD q n = 1 :=
  list_prod_mul_inv (List.finRange n) (dInv q) (d q) (fun a b ↦ (d_mul_dInv_comm b a).symm)
    dInv_mul_d

private theorem list_prod_conj {n : ℕ} {q : F} (l : List (Fin n)) (g : Fin n → UqGl F q n)
    (x : UqGl F q n) (c : Fin n → F) (hc : ∀ j, g j * x = c j • (x * g j)) :
    (l.map g).prod * x = (l.map c).prod • (x * (l.map g).prod) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    calc g a * (t.map g).prod * x = g a * ((t.map g).prod * x) := mul_assoc _ _ _
      _ = (t.map c).prod • (g a * x * (t.map g).prod) := by rw [ih, mul_smul_comm, ← mul_assoc]
      _ = (c a * (t.map c).prod) • (x * (g a * (t.map g).prod)) := by
            rw [hc a, smul_mul_assoc, smul_smul, mul_comm (t.map c).prod, mul_assoc]

private theorem prod_scale_eq_one {n : ℕ} {a b : F} (hab : a * b = 1) (i : Fin (n - 1)) :
    (∏ j : Fin n,
      if (j : ℕ) = (i : ℕ) + 1 then a else if (j : ℕ) = (i : ℕ) then b else 1) = 1 := by
  have hfac : ∀ j : Fin n, (if (j : ℕ) = (i : ℕ) + 1 then a else if (j : ℕ) = (i : ℕ) then b
      else 1) = (if j = ⟨i.val + 1, by omega⟩ then a else 1) *
        (if j = ⟨i.val, by omega⟩ then b else 1) := fun j ↦ by
    simp only [Fin.ext_iff]; split_ifs <;> first | omega | simp
  simp only [hfac, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, hab]

/-- `d q j` commutes with `prodD q n`. -/
theorem commute_d_prodD (q : F) {n : ℕ} (j : Fin n) : Commute (d q j) (prodD q n) :=
  Commute.list_prod_right _ _ fun _ hx ↦ by
    obtain ⟨j', _, rfl⟩ := List.mem_map.mp hx; exact d_comm j j'

/-- `dInv q j` commutes with `prodD q n`. -/
theorem commute_dInv_prodD (q : F) {n : ℕ} (j : Fin n) : Commute (dInv q j) (prodD q n) :=
  Commute.list_prod_right _ _ fun _ hx ↦ by
    obtain ⟨j', _, rfl⟩ := List.mem_map.mp hx; exact (d_mul_dInv_comm j' j).symm

/-- `e q i` commutes with `prodD q n`. -/
theorem commute_e_prodD (q : F) {n : ℕ} (i : Fin (n - 1)) : Commute (e q i) (prodD q n) := by
  rw [Commute, SemiconjBy]; symm; by_cases hq : q = 0; · subst hq; simp
  · rw [prodD_def, list_prod_conj _ (d q) (e q i) (fun j ↦ cartanScale q j i)
      (fun j ↦ d_mul_e j i), ← Fin.prod_univ_def (M := F)]
    simp only [cartanScale_def]; rw [prod_scale_eq_one (mul_inv_cancel₀ hq) i, one_smul]

/-- `f q i` commutes with `prodD q n`. -/
theorem commute_f_prodD (q : F) {n : ℕ} (i : Fin (n - 1)) : Commute (f q i) (prodD q n) := by
  rw [Commute, SemiconjBy]; symm; by_cases hq : q = 0; · subst hq; simp
  · rw [prodD_def, list_prod_conj _ (d q) (f q i) (fun j ↦ cartanScaleInv q j i)
      (fun j ↦ d_mul_f j i), ← Fin.prod_univ_def (M := F)]
    simp only [cartanScaleInv_def]; rw [prod_scale_eq_one (inv_mul_cancel₀ hq) i, one_smul]

/-- The quantum determinant `prodD q n` lies in the center of `UqGl F q n`. -/
theorem prodD_mem_center (q : F) (n : ℕ) : prodD q n ∈ Subalgebra.center F (UqGl F q n) :=
  Subalgebra.mem_center_iff.mpr fun b ↦ (commute_of_commute_generators
    (commute_d_prodD q) (commute_e_prodD q) (commute_f_prodD q) b).eq

/-- The quantum determinant `prodD q n` is group-like: `Δ(prodD q n) = prodD q n ⊗ₜ prodD q n`. -/
@[simp] theorem comul_prodD (q : F) (n : ℕ) :
    Coalgebra.comul (R := F) (prodD q n) = prodD q n ⊗ₜ[F] prodD q n := by
  change (comul q n) (prodD q n) = prodD q n ⊗ₜ[F] prodD q n
  rw [prodD_def, map_list_prod, List.map_map]
  induction List.finRange n with
  | nil => simp [Algebra.TensorProduct.one_def]
  | cons j t ih =>
    simp only [List.map_cons, List.prod_cons] at ih ⊢
    rw [Function.comp_apply, ih, comul_apply, comul_d, Algebra.TensorProduct.tmul_mul_tmul]

/-- The counit sends `prodD q n` to `1`. -/
@[simp] theorem counit_prodD (q : F) (n : ℕ) : Coalgebra.counit (R := F) (prodD q n) = 1 := by
  change (counit q n) (prodD q n) = 1; rw [prodD_def, map_list_prod, List.map_map]
  exact List.prod_eq_one fun x hx ↦ by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact counit_d (n := n) (q := q) j

/-- The antipode sends `prodD q n` to `prodDInv q n`. -/
@[simp] theorem antipode_prodD (q : F) (n : ℕ) :
    HopfAlgebra.antipode F (prodD q n) = prodDInv q n := by
  apply MulOpposite.op_injective
  rw [← antipodeOp_apply, prodD_def, prodDInv_def, map_list_prod, List.map_map]
  induction List.finRange n with
  | nil => simp
  | cons j t ih =>
    have hc : Commute (dInv q j) (t.map (dInv q)).prod := Commute.list_prod_right _ _ fun x hx ↦
      by obtain ⟨j', _, rfl⟩ := List.mem_map.mp hx; exact dInv_comm j j'
    simp only [List.map_cons, List.prod_cons] at ih ⊢
    rw [Function.comp_apply, ih, antipodeOp_apply, antipode_d, ← MulOpposite.op_mul, hc.eq]

/-- In `stdRep hq`, `prodD q n` acts as the scalar `q` on every standard basis vector. -/
@[simp] theorem stdRep_prodD_single {q : F} {n : ℕ} (hq : q - q⁻¹ ≠ 0) (r : Fin n) :
    stdRep hq (prodD q n) (Pi.single r 1) = q • Pi.single r 1 := by
  rw [prodD_def, map_list_prod, List.map_map]
  have h : ∀ l : List (Fin n), (l.map (stdRep hq ∘ d q)).prod (Pi.single r 1) =
      (l.map fun j ↦ if r = j then q else 1).prod • Pi.single r 1 := fun l ↦ by
    induction l with
    | nil => simp
    | cons j t ih =>
      simp only [List.map_cons, List.prod_cons, Function.comp_apply, mul_apply_eq_comp]
      rw [ih, map_smul, stdRep_d_single, smul_smul, mul_comm]
  rw [h, ← Fin.prod_univ_def (M := F), Finset.prod_ite_eq Finset.univ r (fun _ ↦ q)]; simp
end CentralDeterminant

section Witnesses
variable {q : F} {n : ℕ}
/-- Whenever `q - q⁻¹ ≠ 0`, every raising generator `e q i` is nonzero. -/
theorem e_ne_zero (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1)) : e q i ≠ 0 := fun h ↦
  single_ne_zero (n := n) ⟨i.val + 1, by have := i.isLt; omega⟩ <| by
    simpa only [map_zero, LinearMap.zero_apply, stdRep_e_single, ↓reduceIte] using
      congrArg (fun a ↦ stdRep hq a (Pi.single ⟨i.val, by omega⟩ 1)) h

/-- Whenever `q - q⁻¹ ≠ 0`, every lowering generator `f q i` is nonzero. -/
theorem f_ne_zero (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1)) : f q i ≠ 0 := fun h ↦
  single_ne_zero (n := n) ⟨i.val, by have := i.isLt; omega⟩ <| by
    simpa only [map_zero, LinearMap.zero_apply, stdRep_f_single, ↓reduceIte] using
      congrArg (fun a ↦ stdRep hq a (Pi.single ⟨i.val + 1, by have := i.isLt; omega⟩ 1)) h

/-- Whenever `q - q⁻¹ ≠ 0`, `d q j` and `dInv q j` are distinct. -/
theorem d_ne_dInv (hq : q - q⁻¹ ≠ 0) (j : Fin n) : d q j ≠ dInv q j := fun h ↦ hq <|
  sub_eq_zero.mpr <| by
    simpa only [stdRep_d_single, stdRep_dInv_single, ↓reduceIte, Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one] using
      congrFun (congrArg (fun a ↦ stdRep hq a (Pi.single j 1)) h) j

/-- Whenever `q - q⁻¹ ≠ 0`, distinct indices give distinct Cartan generators `d q j ≠ d q j'`. -/
theorem d_ne_of_ne (hq : q - q⁻¹ ≠ 0) {j j' : Fin n} (hjj' : j ≠ j') : d q j ≠ d q j' := fun h ↦
  hq <| by
    have hev := congrFun (congrArg (fun a ↦ stdRep hq a (Pi.single j 1)) h) j
    simp only [stdRep_d_single, ↓reduceIte, hjj', Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one] at hev
    rw [hev, inv_one, sub_self]

/-- Whenever `q - q⁻¹ ≠ 0`, `e q i` and `f q i` do not commute. -/
theorem not_commute_e_f (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1)) : ¬ Commute (e q i) (f q i) :=
  fun h ↦ single_ne_zero (n := n) ⟨i.val + 1, by have := i.isLt; omega⟩ <| by
    simpa only [map_mul, mul_apply_eq_comp, stdRep_f_single, stdRep_e_single, ↓reduceIte,
      Fin.ext_iff, Nat.add_right_cancel_iff, Nat.add_eq_left, Nat.one_ne_zero, map_zero] using
      congrArg (fun a ↦ stdRep hq a (Pi.single ⟨i.val + 1, by have := i.isLt; omega⟩ 1)) h.eq

/-- For `n ≥ 1` and `q - q⁻¹ ≠ 0`, `UqGl F q n` is nontrivial. -/
theorem nontrivial (hq : q - q⁻¹ ≠ 0) (hn : 0 < n) : Nontrivial (UqGl F q n) :=
  ⟨⟨d q ⟨0, hn⟩, dInv q ⟨0, hn⟩, d_ne_dInv hq ⟨0, hn⟩⟩⟩

/-- Concrete witness for `n = 2` over `ℚ` at `q = 2`: generators are nonzero, `D_0 ≠ D_1`, and
`prodD 2 2` is central. -/
theorem rat_two_witness : e (2 : ℚ) (n := 2) 0 ≠ 0 ∧ f (2 : ℚ) (n := 2) 0 ≠ 0 ∧
    d (2 : ℚ) (0 : Fin 2) ≠ d (2 : ℚ) (1 : Fin 2) ∧
    prodD (2 : ℚ) 2 ∈ Subalgebra.center ℚ (UqGl ℚ 2 2) ∧ Nontrivial (UqGl ℚ 2 2) := by
  have hq : (2 : ℚ) - (2 : ℚ)⁻¹ ≠ 0 := by norm_num
  exact ⟨e_ne_zero hq 0, f_ne_zero hq 0, d_ne_of_ne hq (by decide), prodD_mem_center 2 2,
    nontrivial hq (by decide)⟩
end Witnesses
end StdRepAndCenter
end UqGl
end QuantumGroup
