/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.Yangian.Sl2LowGenerators
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.TensorProduct.Module

import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Coproduct and Tensor Product Modules for $Y(\mathfrak{sl}_2)$

Over `ℂ`, we construct the coassociative Drinfeld–Levendorskii–Guay coproduct
$\Delta : Y(\mathfrak{sl}_2) \to Y(\mathfrak{sl}_2) \otimes_{\mathbb{C}} Y(\mathfrak{sl}_2)$
(`Yangian.sl2Coproduct`) unconditionally via `Yangian.liftSl2FromLow`, evaluate it on the
degree-$0$ and degree-$1$ generators $e_0, f_0, h_0, h_1, e_1, f_1$, prove coassociativity
(`Yangian.sl2Coproduct_coassoc`), and equip tensor products of left `YangianSl2`-modules with
their canonical `YangianSl2`-module structure via `Yangian.sl2TensorAction` and
`Yangian.Sl2Tensor`.

## Main declarations

* `Yangian.sl2Coproduct`: complex algebra homomorphism
  `YangianSl2 →ₐ[ℂ] YangianSl2 ⊗[ℂ] YangianSl2`.
* `Yangian.sl2Coproduct_sl2E_zero`, `Yangian.sl2Coproduct_sl2F_zero`,
  `Yangian.sl2Coproduct_sl2H_zero`, `Yangian.sl2Coproduct_sl2H_one`,
  `Yangian.sl2Coproduct_sl2E_one`, `Yangian.sl2Coproduct_sl2F_one`: explicit formulas on low-degree
  generators.
* `Yangian.sl2Coproduct_coassoc`: coassociativity of `Yangian.sl2Coproduct`.
* `Yangian.sl2TensorAction`, `Yangian.sl2TensorAction_tmul`: action of `YangianSl2` on
  `M ⊗[ℂ] N`.
* `Yangian.Sl2Tensor`: bundled tensor product of two `YangianSl2`-modules over `ℂ` carrying
  canonical `Module YangianSl2` and `IsScalarTower ℂ YangianSl2` instances without scalar
  diamonds.
-/

public section

open scoped TensorProduct

universe u v

namespace Yangian

section CommHelpers

private abbrev comm {A : Type*} [Ring A] (a b : A) : A := a * b - b * a

private lemma comm_self {A : Type*} [Ring A] (a : A) : comm a a = 0 := sub_self _

private lemma comm_anticomm {A : Type*} [Ring A] (a b : A) : comm a b = -comm b a := by
  simp only [comm]; abel

private lemma comm_add_left {A : Type*} [Ring A] (a b c : A) :
    comm (a + b) c = comm a c + comm b c := by simp only [comm]; noncomm_ring

private lemma comm_add_right {A : Type*} [Ring A] (a b c : A) :
    comm a (b + c) = comm a b + comm a c := by simp only [comm]; noncomm_ring

private lemma comm_sub_left {A : Type*} [Ring A] (a b c : A) :
    comm (a - b) c = comm a c - comm b c := by simp only [comm]; noncomm_ring

private lemma comm_sub_right {A : Type*} [Ring A] (a b c : A) :
    comm a (b - c) = comm a b - comm a c := by simp only [comm]; noncomm_ring

private lemma comm_smul_left {A : Type*} [Ring A] [Algebra ℂ A] (c : ℂ) (a b : A) :
    comm (c • a) b = c • comm a b := by
  simp only [comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

private lemma comm_smul_right {A : Type*} [Ring A] [Algebra ℂ A] (c : ℂ) (a b : A) :
    comm a (c • b) = c • comm a b := by
  simp only [comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

private lemma comm_neg_right {A : Type*} [Ring A] (a b : A) : comm a (-b) = -comm a b := by
  simp only [comm]; noncomm_ring

private lemma comm_one_right {A : Type*} [Ring A] (a : A) : comm a 1 = 0 := by
  simp only [comm]; noncomm_ring

private lemma comm_mul_left {A : Type*} [Ring A] (a b c : A) :
    comm (a * b) c = a * comm b c + comm a c * b := by simp only [comm]; noncomm_ring

private lemma comm_mul_right {A : Type*} [Ring A] (a b c : A) :
    comm a (b * c) = comm a b * c + b * comm a c := by simp only [comm]; noncomm_ring

private lemma comm_sq_right {A : Type*} [Ring A] (a b : A) :
    comm a (b ^ 2) = comm a b * b + b * comm a b := by rw [sq, comm_mul_right]

private lemma half_mul_two : ((1 : ℂ) / 2) * 2 = 1 := by norm_num

private lemma two_mul_half : (2 : ℂ) * ((1 : ℂ) / 2) = 1 := by norm_num

private lemma two_c_smul {A : Type*} [Ring A] [Algebra ℂ A] (x : A) : (2 : ℂ) • x = x + x := by
  rw [← one_add_one_eq_two, add_smul, one_smul]

private lemma comm_h (r s : ℕ) : comm (sl2H r) (sl2H s) = 0 := sub_eq_zero.mpr (sl2H_comm r s)

private lemma comm_h0_e (s : ℕ) : comm (sl2H 0) (sl2E s) = (2 : ℂ) • sl2E s :=
  sl2H_zero_comm_sl2E s

private lemma comm_h0_f (s : ℕ) : comm (sl2H 0) (sl2F s) = -((2 : ℂ) • sl2F s) := by
  rw [comm, sl2H_zero_comm_sl2F s, neg_smul]

private lemma comm_e_f (r s : ℕ) : comm (sl2E r) (sl2F s) = sl2H (r + s) := sl2E_comm_sl2F r s

private lemma comm_e1_e0 : comm (sl2E 1) (sl2E 0) = sl2E 0 ^ 2 := sl2E_succ_comm_sl2E_self 0

private lemma comm_f1_f0 : comm (sl2F 1) (sl2F 0) = -(sl2F 0 ^ 2) := sl2F_succ_comm_sl2F_self 0

end CommHelpers

section Coproduct

private noncomputable def deltaE0 : YangianSl2 ⊗[ℂ] YangianSl2 :=
  sl2E 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] sl2E 0

private noncomputable def deltaF0 : YangianSl2 ⊗[ℂ] YangianSl2 :=
  sl2F 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] sl2F 0

private noncomputable def deltaH0 : YangianSl2 ⊗[ℂ] YangianSl2 :=
  sl2H 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] sl2H 0

private noncomputable def deltaT : YangianSl2 ⊗[ℂ] YangianSl2 :=
  (sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2)) ⊗ₜ[ℂ] 1 +
    1 ⊗ₜ[ℂ] (sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2)) -
    (2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] sl2E 0)

private lemma comm_tmul_left_one (a c d : YangianSl2) :
    comm (a ⊗ₜ[ℂ] (1 : YangianSl2)) (c ⊗ₜ[ℂ] d) = comm a c ⊗ₜ[ℂ] d := by
  simp only [comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    TensorProduct.sub_tmul]

private lemma comm_tmul_right_one (a b d : YangianSl2) :
    comm ((1 : YangianSl2) ⊗ₜ[ℂ] b) (a ⊗ₜ[ℂ] d) = a ⊗ₜ[ℂ] comm b d := by
  simp only [comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    TensorProduct.tmul_sub]

private lemma comm_h0_t_gen :
    comm (sl2H 0) (sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2)) = 0 := by
  rw [comm_sub_right, comm_h 0 1, comm_smul_right, comm_sq_right,
    comm_h 0 0, mul_zero, zero_mul, add_zero, smul_zero, sub_self]

private lemma comm_t_e0_gen :
    comm (sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2)) (sl2E 0) = (2 : ℂ) • sl2E 1 := by
  have hx1 := congr_arg ((2 : ℂ) • ·) (sl2E_succ_eq 0)
  rw [smul_smul, two_mul_half, one_smul] at hx1
  exact hx1.symm

private lemma comm_t_f0_gen :
    comm (sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2)) (sl2F 0) = -((2 : ℂ) • sl2F 1) := by
  have hx1 := congr_arg ((2 : ℂ) • ·) (sl2F_succ_eq 0)
  rw [smul_neg, smul_smul, two_mul_half, one_smul] at hx1
  calc comm (sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2)) (sl2F 0)
      = -(-comm (sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2)) (sl2F 0)) := (neg_neg _).symm
    _ = -((2 : ℂ) • sl2F 1) := by rw [← hx1]

private lemma delta_comm_h0_t : deltaH0 * deltaT = deltaT * deltaH0 := by
  have ht1 : comm (sl2H 0 ⊗ₜ[ℂ] (1 : YangianSl2))
      ((sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2)) ⊗ₜ[ℂ] (1 : YangianSl2)) = 0 := by
    rw [comm_tmul_left_one, comm_h0_t_gen, TensorProduct.zero_tmul]
  have ht2 : comm ((1 : YangianSl2) ⊗ₜ[ℂ] sl2H 0)
      ((1 : YangianSl2) ⊗ₜ[ℂ] (sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2))) = 0 := by
    rw [comm_tmul_right_one, comm_h0_t_gen, TensorProduct.tmul_zero]
  have h1 : comm (sl2H 0 ⊗ₜ[ℂ] (1 : YangianSl2)) (sl2F 0 ⊗ₜ[ℂ] sl2E 0) =
      -((2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] sl2E 0)) := by
    rw [comm_tmul_left_one, comm_h0_f 0, TensorProduct.neg_tmul, TensorProduct.smul_tmul']
  have h2 : comm ((1 : YangianSl2) ⊗ₜ[ℂ] sl2H 0) (sl2F 0 ⊗ₜ[ℂ] sl2E 0) =
      (2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] sl2E 0) := by
    rw [comm_tmul_right_one, comm_h0_e 0, TensorProduct.tmul_smul]
  apply sub_eq_zero.mp
  change comm deltaH0 deltaT = 0
  simp only [deltaH0, deltaT]
  simp only [comm_add_left, comm_sub_right, comm_add_right, comm_smul_right,
    comm_tmul_left_one, comm_tmul_right_one, comm_one_right,
    TensorProduct.tmul_zero, TensorProduct.zero_tmul,
    ht1, ht2, h1, h2, add_zero, sub_zero, neg_add_cancel, smul_zero]

private lemma delta_comm_h0_e0 : deltaH0 * deltaE0 - deltaE0 * deltaH0 = (2 : ℂ) • deltaE0 := by
  change comm deltaH0 deltaE0 = (2 : ℂ) • deltaE0
  simp only [deltaH0, deltaE0]
  simp only [comm_add_left, comm_add_right, comm_tmul_left_one,
    comm_tmul_right_one, comm_h0_e 0, comm_one_right,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]

private lemma delta_comm_h0_f0 :
    deltaH0 * deltaF0 - deltaF0 * deltaH0 = -(2 : ℂ) • deltaF0 := by
  change comm deltaH0 deltaF0 = -(2 : ℂ) • deltaF0
  simp only [deltaH0, deltaF0]
  simp only [comm_add_left, comm_add_right, comm_tmul_left_one,
    comm_tmul_right_one, comm_h0_f 0, comm_one_right,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_add, neg_smul]

private lemma delta_comm_e0_f0 : deltaE0 * deltaF0 - deltaF0 * deltaE0 = deltaH0 := by
  change comm deltaE0 deltaF0 = deltaH0
  simp only [deltaE0, deltaF0, deltaH0]
  simp only [comm_add_left, comm_add_right, comm_tmul_left_one,
    comm_tmul_right_one, comm_e_f 0 0, zero_add, comm_one_right,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]

private lemma delta_e1_eq :
    ((1 : ℂ) / 2) • comm deltaT deltaE0 =
      sl2E 1 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] sl2E 1 + sl2H 0 ⊗ₜ[ℂ] sl2E 0 := by
  have ht1 : comm ((sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2)) ⊗ₜ[ℂ] (1 : YangianSl2))
      (sl2E 0 ⊗ₜ[ℂ] (1 : YangianSl2)) = (2 : ℂ) • (sl2E 1 ⊗ₜ[ℂ] 1) := by
    rw [comm_tmul_left_one, comm_t_e0_gen, TensorProduct.smul_tmul']
  have ht2 : comm ((1 : YangianSl2) ⊗ₜ[ℂ] (sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2)))
      ((1 : YangianSl2) ⊗ₜ[ℂ] sl2E 0) = (2 : ℂ) • (1 ⊗ₜ[ℂ] sl2E 1) := by
    rw [comm_tmul_right_one, comm_t_e0_gen, TensorProduct.tmul_smul]
  have h1 : comm (sl2F 0 ⊗ₜ[ℂ] sl2E 0) (sl2E 0 ⊗ₜ[ℂ] (1 : YangianSl2)) =
      -(sl2H 0 ⊗ₜ[ℂ] sl2E 0) := by
    rw [comm_anticomm, comm_tmul_left_one, comm_e_f 0 0, zero_add]
  have h2 : comm (sl2F 0 ⊗ₜ[ℂ] sl2E 0) ((1 : YangianSl2) ⊗ₜ[ℂ] sl2E 0) = 0 := by
    rw [comm_anticomm, comm_tmul_right_one, comm_self, TensorProduct.tmul_zero, neg_zero]
  simp only [deltaT, deltaE0]
  simp only [comm_sub_left, comm_add_left, comm_add_right, comm_smul_left,
    comm_tmul_left_one, comm_tmul_right_one, comm_one_right,
    ht1, ht2, h1, h2,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    smul_add, smul_sub, smul_neg, smul_smul, half_mul_two, one_smul]
  abel

private lemma delta_f1_eq :
    -(((1 : ℂ) / 2) • comm deltaT deltaF0) =
      sl2F 1 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] sl2F 1 + sl2F 0 ⊗ₜ[ℂ] sl2H 0 := by
  have ht1 : comm ((sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2)) ⊗ₜ[ℂ] (1 : YangianSl2))
      (sl2F 0 ⊗ₜ[ℂ] (1 : YangianSl2)) = -((2 : ℂ) • (sl2F 1 ⊗ₜ[ℂ] 1)) := by
    rw [comm_tmul_left_one, comm_t_f0_gen, TensorProduct.neg_tmul, TensorProduct.smul_tmul']
  have ht2 : comm ((1 : YangianSl2) ⊗ₜ[ℂ] (sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2)))
      ((1 : YangianSl2) ⊗ₜ[ℂ] sl2F 0) = -((2 : ℂ) • (1 ⊗ₜ[ℂ] sl2F 1)) := by
    rw [comm_tmul_right_one, comm_t_f0_gen, TensorProduct.tmul_neg, TensorProduct.tmul_smul]
  have h1 : comm (sl2F 0 ⊗ₜ[ℂ] sl2E 0) (sl2F 0 ⊗ₜ[ℂ] (1 : YangianSl2)) = 0 := by
    rw [comm_anticomm, comm_tmul_left_one, comm_self, TensorProduct.zero_tmul, neg_zero]
  have h2 : comm (sl2F 0 ⊗ₜ[ℂ] sl2E 0) ((1 : YangianSl2) ⊗ₜ[ℂ] sl2F 0) =
      sl2F 0 ⊗ₜ[ℂ] sl2H 0 := by
    rw [comm_anticomm, comm_tmul_right_one, comm_anticomm (sl2F 0), comm_e_f 0 0,
      zero_add, TensorProduct.tmul_neg, neg_neg]
  simp only [deltaT, deltaF0]
  simp only [comm_sub_left, comm_add_left, comm_add_right, comm_smul_left,
    comm_tmul_left_one, comm_tmul_right_one, comm_one_right,
    ht1, ht2, h1, h2,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    smul_add, smul_sub, smul_neg, neg_add, neg_sub,
    smul_smul, half_mul_two, one_smul]
  abel

private lemma delta_h1_eq :
    deltaT + ((1 : ℂ) / 2) • (deltaH0 ^ 2) =
      sl2H 1 ⊗ₜ[ℂ] 1 + sl2H 0 ⊗ₜ[ℂ] sl2H 0 + 1 ⊗ₜ[ℂ] sl2H 1 -
        (2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] sl2E 0) := by
  have hsq : deltaH0 ^ 2 =
      (sl2H 0 ^ 2) ⊗ₜ[ℂ] 1 + (2 : ℂ) • (sl2H 0 ⊗ₜ[ℂ] sl2H 0) + 1 ⊗ₜ[ℂ] (sl2H 0 ^ 2) := by
    simp only [deltaH0, sq, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, two_c_smul]
    abel
  simp only [deltaT, hsq, smul_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, half_mul_two, one_smul]
  abel

private lemma delta_ht_eq :
    (((1 : ℂ) / 2) • (deltaT * deltaE0 - deltaE0 * deltaT)) * deltaF0 -
      deltaF0 * (((1 : ℂ) / 2) • (deltaT * deltaE0 - deltaE0 * deltaT)) -
      ((1 : ℂ) / 2) • deltaH0 ^ 2 = deltaT := by
  change comm (((1 : ℂ) / 2) • comm deltaT deltaE0) deltaF0 -
    ((1 : ℂ) / 2) • deltaH0 ^ 2 = deltaT
  rw [delta_e1_eq]
  have h_cross1 : comm (sl2H 0 ⊗ₜ[ℂ] sl2E 0) (sl2F 0 ⊗ₜ[ℂ] (1 : YangianSl2)) =
      -((2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] sl2E 0)) := by
    rw [comm_anticomm, comm_tmul_left_one, comm_anticomm (sl2F 0), comm_h0_f 0,
      neg_neg, TensorProduct.smul_tmul', ← TensorProduct.neg_tmul]
  have h_cross2 : comm (sl2H 0 ⊗ₜ[ℂ] sl2E 0) ((1 : YangianSl2) ⊗ₜ[ℂ] sl2F 0) =
      sl2H 0 ⊗ₜ[ℂ] sl2H 0 := by
    rw [comm_anticomm, comm_tmul_right_one, comm_anticomm (sl2F 0), comm_e_f 0 0,
      zero_add, TensorProduct.tmul_neg, neg_neg]
  have h_br : comm (sl2E 1 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] sl2E 1 + sl2H 0 ⊗ₜ[ℂ] sl2E 0)
      deltaF0 = deltaT + ((1 : ℂ) / 2) • (deltaH0 ^ 2) := by
    rw [delta_h1_eq]
    simp only [deltaF0]
    simp only [comm_add_left, comm_add_right, comm_tmul_left_one, comm_tmul_right_one,
      comm_e_f 1 0, zero_add, comm_one_right, h_cross1, h_cross2,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
    abel
  rw [h_br, add_sub_cancel_right]

private lemma delta_e1_e0 :
    (((1 : ℂ) / 2) • (deltaT * deltaE0 - deltaE0 * deltaT)) * deltaE0 -
      deltaE0 * (((1 : ℂ) / 2) • (deltaT * deltaE0 - deltaE0 * deltaT)) = deltaE0 ^ 2 := by
  change comm (((1 : ℂ) / 2) • comm deltaT deltaE0) deltaE0 = deltaE0 ^ 2
  rw [delta_e1_eq]
  have h_c1 : comm (sl2H 0 ⊗ₜ[ℂ] sl2E 0) (sl2E 0 ⊗ₜ[ℂ] (1 : YangianSl2)) =
      (2 : ℂ) • (sl2E 0 ⊗ₜ[ℂ] sl2E 0) := by
    rw [comm_anticomm (sl2H 0 ⊗ₜ[ℂ] sl2E 0), comm_tmul_left_one, comm_anticomm (sl2E 0),
      comm_h0_e 0, TensorProduct.neg_tmul, TensorProduct.smul_tmul', neg_neg]
  have h_c2 : comm (sl2H 0 ⊗ₜ[ℂ] sl2E 0) ((1 : YangianSl2) ⊗ₜ[ℂ] sl2E 0) = 0 := by
    rw [comm_anticomm (sl2H 0 ⊗ₜ[ℂ] sl2E 0), comm_tmul_right_one, comm_self,
      TensorProduct.tmul_zero, neg_zero]
  simp only [deltaE0, sq]
  simp only [comm_add_left, comm_add_right, comm_tmul_left_one, comm_tmul_right_one,
    comm_e1_e0, comm_one_right, h_c1, h_c2, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, add_zero, zero_add, add_mul, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, sq, two_c_smul]
  abel

private lemma delta_f1_f0 :
    (-(((1 : ℂ) / 2) • (deltaT * deltaF0 - deltaF0 * deltaT))) * deltaF0 -
      deltaF0 * (-(((1 : ℂ) / 2) • (deltaT * deltaF0 - deltaF0 * deltaT))) =
      -(deltaF0 ^ 2) := by
  change comm (-(((1 : ℂ) / 2) • comm deltaT deltaF0)) deltaF0 = -(deltaF0 ^ 2)
  rw [delta_f1_eq]
  have h_c1 : comm (sl2F 0 ⊗ₜ[ℂ] sl2H 0) (sl2F 0 ⊗ₜ[ℂ] (1 : YangianSl2)) = 0 := by
    rw [comm_anticomm (sl2F 0 ⊗ₜ[ℂ] sl2H 0), comm_tmul_left_one, comm_self,
      TensorProduct.zero_tmul, neg_zero]
  have h_c2 : comm (sl2F 0 ⊗ₜ[ℂ] sl2H 0) ((1 : YangianSl2) ⊗ₜ[ℂ] sl2F 0) =
      -((2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] sl2F 0)) := by
    rw [comm_anticomm (sl2F 0 ⊗ₜ[ℂ] sl2H 0), comm_tmul_right_one, comm_anticomm (sl2F 0),
      comm_h0_f 0, neg_neg, TensorProduct.tmul_smul]
  simp only [deltaF0, sq]
  simp only [comm_add_left, comm_add_right, comm_tmul_left_one, comm_tmul_right_one,
    comm_f1_f0, comm_one_right, h_c1, h_c2, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, add_zero, zero_add, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
    add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, sq, two_c_smul]
  abel

private lemma comm_tmul_left (a b c d : YangianSl2) :
    comm (a ⊗ₜ[ℂ] b) (c ⊗ₜ[ℂ] d) =
      comm a c ⊗ₜ[ℂ] (b * d) + (c * a) ⊗ₜ[ℂ] comm b d := by
  simp only [comm, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub]
  abel

private lemma comm_tmul_right (a b c d : YangianSl2) :
    comm (a ⊗ₜ[ℂ] b) (c ⊗ₜ[ℂ] d) =
      (a * c) ⊗ₜ[ℂ] comm b d + comm a c ⊗ₜ[ℂ] (d * b) := by
  simp only [comm, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub]
  abel

private lemma comm_h1_e0 :
    comm (sl2H 1) (sl2E 0) = (2 : ℂ) • sl2E 1 + (sl2H 0 * sl2E 0 + sl2E 0 * sl2H 0) := by
  have hs := sub_eq_iff_eq_add.mp (sl2H_succ_comm_sl2E 0 0)
  rw [sl2H_zero_comm_sl2E 1] at hs
  calc comm (sl2H 1) (sl2E 0)
      = sl2H (0 + 1) * sl2E 0 - sl2E 0 * sl2H (0 + 1) := rfl
    _ = (2 : ℂ) • sl2E 1 + (sl2H 0 * sl2E 0 + sl2E 0 * sl2H 0) := by rw [hs]; abel

private lemma comm_h1_f0 :
    comm (sl2H 1) (sl2F 0) = -((2 : ℂ) • sl2F 1) - (sl2H 0 * sl2F 0 + sl2F 0 * sl2H 0) := by
  have hs := sl2H_succ_comm_sl2F 0 0
  have hf1 : sl2H 0 * sl2F 1 - sl2F 1 * sl2H 0 = -((2 : ℂ) • sl2F 1) := by
    rw [sl2H_zero_comm_sl2F 1, neg_smul]
  rw [hf1, sub_neg_eq_add] at hs
  calc comm (sl2H 1) (sl2F 0)
      = (sl2H (0 + 1) * sl2F 0 - sl2F 0 * sl2H (0 + 1) + (2 : ℂ) • sl2F 1) -
          (2 : ℂ) • sl2F 1 := by abel_nf
    _ = -((2 : ℂ) • sl2F 1) - (sl2H 0 * sl2F 0 + sl2F 0 * sl2H 0) := by rw [hs]; abel

private lemma comm_h2_e0 :
    comm (sl2H 2) (sl2E 0) =
      comm (sl2H 1) (sl2E 1) + (sl2H 1 * sl2E 0 + sl2E 0 * sl2H 1) := by
  have hs := sub_eq_iff_eq_add.mp (sl2H_succ_comm_sl2E 1 0)
  simp only [Nat.zero_add] at hs
  calc comm (sl2H 2) (sl2E 0)
      = sl2H (1 + 1) * sl2E 0 - sl2E 0 * sl2H (1 + 1) := rfl
    _ = comm (sl2H 1) (sl2E 1) + (sl2H 1 * sl2E 0 + sl2E 0 * sl2H 1) := by
          rw [hs]; simp only [comm]; abel

private lemma comm_h2_f0 :
    comm (sl2H 2) (sl2F 0) =
      comm (sl2H 1) (sl2F 1) - (sl2H 1 * sl2F 0 + sl2F 0 * sl2H 1) := by
  have hs := sub_eq_iff_eq_add.mp (sl2H_succ_comm_sl2F 1 0)
  simp only [Nat.zero_add] at hs
  calc comm (sl2H 2) (sl2F 0)
      = sl2H (1 + 1) * sl2F 0 - sl2F 0 * sl2H (1 + 1) := rfl
    _ = comm (sl2H 1) (sl2F 1) - (sl2H 1 * sl2F 0 + sl2F 0 * sl2H 1) := by
          rw [hs]; simp only [comm]; abel

private lemma delta_e2_eq :
    ((1 : ℂ) / 2) • comm deltaT (((1 : ℂ) / 2) • comm deltaT deltaE0) =
      sl2E 2 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] sl2E 2 +
        sl2H 0 ⊗ₜ[ℂ] sl2E 1 + sl2H 1 ⊗ₜ[ℂ] sl2E 0 -
        sl2F 0 ⊗ₜ[ℂ] (sl2E 0 ^ 2) := by
  rw [delta_e1_eq]
  have ht_e1 : comm (sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2)) (sl2E 1) = (2 : ℂ) • sl2E 2 := by
    have h := congr_arg ((2 : ℂ) • ·) (sl2E_succ_eq 1)
    rw [smul_smul, two_mul_half, one_smul] at h
    exact h.symm
  have ht1 : comm ((sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2)) ⊗ₜ[ℂ] (1 : YangianSl2))
      (sl2E 1 ⊗ₜ[ℂ] (1 : YangianSl2)) = (2 : ℂ) • (sl2E 2 ⊗ₜ[ℂ] 1) := by
    rw [comm_tmul_left_one, ht_e1, TensorProduct.smul_tmul']
  have ht2 : comm ((1 : YangianSl2) ⊗ₜ[ℂ] (sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2)))
      ((1 : YangianSl2) ⊗ₜ[ℂ] sl2E 1) = (2 : ℂ) • (1 ⊗ₜ[ℂ] sl2E 2) := by
    rw [comm_tmul_right_one, ht_e1, TensorProduct.tmul_smul]
  have ht3 : comm ((1 : YangianSl2) ⊗ₜ[ℂ] (sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2)))
      (sl2H 0 ⊗ₜ[ℂ] sl2E 0) = (2 : ℂ) • (sl2H 0 ⊗ₜ[ℂ] sl2E 1) := by
    rw [comm_tmul_right_one, comm_t_e0_gen, TensorProduct.tmul_smul]
  have ht4 : comm ((sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2)) ⊗ₜ[ℂ] (1 : YangianSl2))
      (sl2H 0 ⊗ₜ[ℂ] sl2E 0) = 0 := by
    rw [comm_tmul_left_one, comm_anticomm _ (sl2H 0), comm_h0_t_gen, neg_zero,
      TensorProduct.zero_tmul]
  have hc1 : comm (sl2F 0 ⊗ₜ[ℂ] sl2E 0) (sl2E 1 ⊗ₜ[ℂ] (1 : YangianSl2)) =
      -(sl2H 1 ⊗ₜ[ℂ] sl2E 0) := by
    rw [comm_anticomm, comm_tmul_left_one, comm_e_f 1 0]
  have hc2 : comm (sl2F 0 ⊗ₜ[ℂ] sl2E 0) ((1 : YangianSl2) ⊗ₜ[ℂ] sl2E 1) =
      -(sl2F 0 ⊗ₜ[ℂ] (sl2E 0 ^ 2)) := by
    rw [comm_anticomm, comm_tmul_right_one, comm_e1_e0]
  have hc3 : comm (sl2F 0 ⊗ₜ[ℂ] sl2E 0) (sl2H 0 ⊗ₜ[ℂ] sl2E 0) =
      (2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] (sl2E 0 ^ 2)) := by
    rw [comm_tmul_left, comm_anticomm (sl2F 0), comm_h0_f 0,
      neg_neg, comm_self, TensorProduct.tmul_zero, add_zero, TensorProduct.smul_tmul', sq]
  simp only [deltaT]
  simp only [comm_sub_left, comm_add_left, comm_add_right, comm_smul_left,
    comm_tmul_left_one, comm_tmul_right_one, comm_one_right,
    ht1, ht2, ht3, ht4, hc1, hc2, hc3,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    smul_add, smul_sub, smul_neg, smul_smul, ← mul_assoc, half_mul_two, one_mul, one_smul]
  simp only [two_c_smul]
  abel

private noncomputable def deltaH1 : YangianSl2 ⊗[ℂ] YangianSl2 :=
  sl2H 1 ⊗ₜ[ℂ] 1 + sl2H 0 ⊗ₜ[ℂ] sl2H 0 + 1 ⊗ₜ[ℂ] sl2H 1 -
    (2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] sl2E 0)

private noncomputable def deltaH2 : YangianSl2 ⊗[ℂ] YangianSl2 :=
  sl2H 2 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] sl2H 2 + sl2H 0 ⊗ₜ[ℂ] sl2H 1 + sl2H 1 ⊗ₜ[ℂ] sl2H 0 -
    (2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] sl2E 1) +
    comm (sl2H 1) (sl2F 0) ⊗ₜ[ℂ] sl2E 0 -
    sl2F 0 ⊗ₜ[ℂ] (sl2E 0 * sl2H 0 + sl2H 0 * sl2E 0)

private lemma delta_h2_eq :
    comm (((1 : ℂ) / 2) • comm deltaT (((1 : ℂ) / 2) • comm deltaT deltaE0))
      deltaF0 = deltaH2 := by
  rw [delta_e2_eq]
  have hsq_f0 : comm (sl2E 0 ^ 2) (sl2F 0) =
      sl2E 0 * sl2H 0 + sl2H 0 * sl2E 0 := by
    rw [sq, comm_mul_left, comm_e_f 0 0]
  have hc1 : comm (sl2H 0 ⊗ₜ[ℂ] sl2E 1) (sl2F 0 ⊗ₜ[ℂ] (1 : YangianSl2)) =
      -((2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] sl2E 1)) := by
    rw [comm_anticomm, comm_tmul_left_one, comm_anticomm (sl2F 0), comm_h0_f 0,
      neg_neg, TensorProduct.smul_tmul']
  have hc2 : comm (sl2H 0 ⊗ₜ[ℂ] sl2E 1) ((1 : YangianSl2) ⊗ₜ[ℂ] sl2F 0) =
      sl2H 0 ⊗ₜ[ℂ] sl2H 1 := by
    rw [comm_anticomm, comm_tmul_right_one, comm_anticomm, comm_e_f 1 0]
    simp only [Nat.add_zero, TensorProduct.tmul_neg, neg_neg]
  have hc3 : comm (sl2H 1 ⊗ₜ[ℂ] sl2E 0) (sl2F 0 ⊗ₜ[ℂ] (1 : YangianSl2)) =
      comm (sl2H 1) (sl2F 0) ⊗ₜ[ℂ] sl2E 0 := by
    rw [comm_anticomm, comm_tmul_left_one, comm_anticomm (sl2F 0), TensorProduct.neg_tmul,
      neg_neg]
  have hc4 : comm (sl2H 1 ⊗ₜ[ℂ] sl2E 0) ((1 : YangianSl2) ⊗ₜ[ℂ] sl2F 0) =
      sl2H 1 ⊗ₜ[ℂ] sl2H 0 := by
    rw [comm_anticomm, comm_tmul_right_one, comm_anticomm, comm_e_f 0 0]
    simp only [Nat.add_zero, TensorProduct.tmul_neg, neg_neg]
  have hc5 : comm (sl2F 0 ⊗ₜ[ℂ] (sl2E 0 ^ 2))
      (sl2F 0 ⊗ₜ[ℂ] (1 : YangianSl2)) = 0 := by
    rw [comm_anticomm, comm_tmul_left_one, comm_self, TensorProduct.zero_tmul, neg_zero]
  have hc6 : comm (sl2F 0 ⊗ₜ[ℂ] (sl2E 0 ^ 2))
      ((1 : YangianSl2) ⊗ₜ[ℂ] sl2F 0) =
      sl2F 0 ⊗ₜ[ℂ] (sl2E 0 * sl2H 0 + sl2H 0 * sl2E 0) := by
    rw [comm_anticomm, comm_tmul_right_one, comm_anticomm, hsq_f0, TensorProduct.tmul_neg,
      neg_neg]
  simp only [deltaF0, deltaH2]
  simp only [comm_sub_left, comm_add_left, comm_add_right,
    comm_tmul_left_one, comm_tmul_right_one, comm_one_right,
    comm_e_f 2 0, hc1, hc2, hc3, hc4, hc5, hc6, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, add_zero]
  abel

private lemma delta_comm_Hdiag_diag :
    comm (sl2H 1 ⊗ₜ[ℂ] (1 : YangianSl2) + sl2H 0 ⊗ₜ[ℂ] sl2H 0 +
        (1 : YangianSl2) ⊗ₜ[ℂ] sl2H 1)
      (sl2H 2 ⊗ₜ[ℂ] (1 : YangianSl2) + (1 : YangianSl2) ⊗ₜ[ℂ] sl2H 2 +
        sl2H 0 ⊗ₜ[ℂ] sl2H 1 + sl2H 1 ⊗ₜ[ℂ] sl2H 0) = 0 := by
  have hd1 : comm (sl2H 0 ⊗ₜ[ℂ] sl2H 0) (sl2H 2 ⊗ₜ[ℂ] (1 : YangianSl2)) = 0 := by
    rw [comm_anticomm, comm_tmul_left_one, comm_h 2 0, TensorProduct.zero_tmul, neg_zero]
  have hd2 : comm (sl2H 0 ⊗ₜ[ℂ] sl2H 0) ((1 : YangianSl2) ⊗ₜ[ℂ] sl2H 2) = 0 := by
    rw [comm_anticomm, comm_tmul_right_one, comm_h 2 0, TensorProduct.tmul_zero, neg_zero]
  have hd3 : comm (sl2H 0 ⊗ₜ[ℂ] sl2H 0) (sl2H 0 ⊗ₜ[ℂ] sl2H 1) = 0 := by
    rw [comm_tmul_left, comm_h 0 0, comm_h 0 1, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero]
  have hd4 : comm (sl2H 0 ⊗ₜ[ℂ] sl2H 0) (sl2H 1 ⊗ₜ[ℂ] sl2H 0) = 0 := by
    rw [comm_tmul_left, comm_h 0 1, comm_h 0 0, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero]
  simp only [comm_add_left, comm_add_right, comm_tmul_left_one, comm_tmul_right_one,
    comm_one_right, comm_h, hd1, hd2, hd3, hd4,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]

private lemma delta_comm_C_diag :
    comm (sl2F 0 ⊗ₜ[ℂ] sl2E 0)
      (sl2H 2 ⊗ₜ[ℂ] (1 : YangianSl2) + (1 : YangianSl2) ⊗ₜ[ℂ] sl2H 2 +
        sl2H 0 ⊗ₜ[ℂ] sl2H 1 + sl2H 1 ⊗ₜ[ℂ] sl2H 0) =
      -(comm (sl2H 1) (sl2F 1) ⊗ₜ[ℂ] sl2E 0) -
        sl2F 0 ⊗ₜ[ℂ] comm (sl2H 1) (sl2E 1) +
        comm (sl2H 1) (sl2F 0) ⊗ₜ[ℂ] sl2E 0 -
        sl2F 0 ⊗ₜ[ℂ] comm (sl2H 1) (sl2E 0) -
        (2 : ℂ) • ((sl2H 0 * sl2F 0) ⊗ₜ[ℂ] sl2E 1) +
        (2 : ℂ) • (sl2F 1 ⊗ₜ[ℂ] (sl2H 0 * sl2E 0)) -
        (sl2H 0 * sl2F 0) ⊗ₜ[ℂ] (sl2E 0 * sl2H 0) +
        (sl2F 0 * sl2H 0) ⊗ₜ[ℂ] (sl2H 0 * sl2E 0) := by
  have hc1 : comm (sl2F 0 ⊗ₜ[ℂ] sl2E 0) (sl2H 2 ⊗ₜ[ℂ] (1 : YangianSl2)) =
      -(comm (sl2H 1) (sl2F 1) ⊗ₜ[ℂ] sl2E 0) +
        (sl2H 1 * sl2F 0) ⊗ₜ[ℂ] sl2E 0 +
        (sl2F 0 * sl2H 1) ⊗ₜ[ℂ] sl2E 0 := by
    rw [comm_anticomm, comm_tmul_left_one, comm_h2_f0, TensorProduct.sub_tmul,
      TensorProduct.add_tmul, neg_sub]
    abel
  have hc2 : comm (sl2F 0 ⊗ₜ[ℂ] sl2E 0) ((1 : YangianSl2) ⊗ₜ[ℂ] sl2H 2) =
      -(sl2F 0 ⊗ₜ[ℂ] comm (sl2H 1) (sl2E 1)) -
        sl2F 0 ⊗ₜ[ℂ] (sl2H 1 * sl2E 0) -
        sl2F 0 ⊗ₜ[ℂ] (sl2E 0 * sl2H 1) := by
    rw [comm_anticomm, comm_tmul_right_one, comm_h2_e0, TensorProduct.tmul_add,
      TensorProduct.tmul_add, neg_add, neg_add]
    abel
  have hc3 : comm (sl2F 0 ⊗ₜ[ℂ] sl2E 0) (sl2H 0 ⊗ₜ[ℂ] sl2H 1) =
      (2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] (sl2E 0 * sl2H 1)) -
        (2 : ℂ) • ((sl2H 0 * sl2F 0) ⊗ₜ[ℂ] sl2E 1) -
        (sl2H 0 * sl2F 0) ⊗ₜ[ℂ] (sl2H 0 * sl2E 0) -
        (sl2H 0 * sl2F 0) ⊗ₜ[ℂ] (sl2E 0 * sl2H 0) := by
    rw [comm_tmul_left, comm_anticomm (sl2F 0), comm_h0_f 0, neg_neg,
      comm_anticomm (sl2E 0), comm_h1_e0,
      TensorProduct.smul_tmul', TensorProduct.tmul_neg, TensorProduct.tmul_add,
      TensorProduct.tmul_add, TensorProduct.tmul_smul, neg_add, neg_add]
    abel
  have hc4 : comm (sl2F 0 ⊗ₜ[ℂ] sl2E 0) (sl2H 1 ⊗ₜ[ℂ] sl2H 0) =
      -((2 : ℂ) • ((sl2F 0 * sl2H 1) ⊗ₜ[ℂ] sl2E 0)) +
        (2 : ℂ) • (sl2F 1 ⊗ₜ[ℂ] (sl2H 0 * sl2E 0)) +
        (sl2H 0 * sl2F 0) ⊗ₜ[ℂ] (sl2H 0 * sl2E 0) +
        (sl2F 0 * sl2H 0) ⊗ₜ[ℂ] (sl2H 0 * sl2E 0) := by
    rw [comm_tmul_right, comm_anticomm (sl2E 0), comm_h0_e 0,
      comm_anticomm (sl2F 0), comm_h1_f0,
      TensorProduct.tmul_neg, TensorProduct.tmul_smul, neg_sub, sub_neg_eq_add,
      TensorProduct.add_tmul, TensorProduct.add_tmul, TensorProduct.smul_tmul']
    abel
  have h_recombine1 : (sl2H 1 * sl2F 0) ⊗ₜ[ℂ] sl2E 0 +
      (sl2F 0 * sl2H 1) ⊗ₜ[ℂ] sl2E 0 -
      (2 : ℂ) • ((sl2F 0 * sl2H 1) ⊗ₜ[ℂ] sl2E 0) =
      comm (sl2H 1) (sl2F 0) ⊗ₜ[ℂ] sl2E 0 := by
    rw [two_c_smul, comm, TensorProduct.sub_tmul]; abel
  have h_recombine2 : -(sl2F 0 ⊗ₜ[ℂ] (sl2H 1 * sl2E 0)) -
      sl2F 0 ⊗ₜ[ℂ] (sl2E 0 * sl2H 1) +
      (2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] (sl2E 0 * sl2H 1)) =
      -(sl2F 0 ⊗ₜ[ℂ] comm (sl2H 1) (sl2E 0)) := by
    rw [two_c_smul, comm, TensorProduct.tmul_sub]; abel
  simp only [comm_add_right, hc1, hc2, hc3, hc4]
  calc -(comm (sl2H 1) (sl2F 1) ⊗ₜ[ℂ] sl2E 0) +
          (sl2H 1 * sl2F 0) ⊗ₜ[ℂ] sl2E 0 +
          (sl2F 0 * sl2H 1) ⊗ₜ[ℂ] sl2E 0 +
        (-(sl2F 0 ⊗ₜ[ℂ] comm (sl2H 1) (sl2E 1)) -
          sl2F 0 ⊗ₜ[ℂ] (sl2H 1 * sl2E 0) -
          sl2F 0 ⊗ₜ[ℂ] (sl2E 0 * sl2H 1)) +
        ((2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] (sl2E 0 * sl2H 1)) -
          (2 : ℂ) • ((sl2H 0 * sl2F 0) ⊗ₜ[ℂ] sl2E 1) -
          (sl2H 0 * sl2F 0) ⊗ₜ[ℂ] (sl2H 0 * sl2E 0) -
          (sl2H 0 * sl2F 0) ⊗ₜ[ℂ] (sl2E 0 * sl2H 0)) +
        (-((2 : ℂ) • ((sl2F 0 * sl2H 1) ⊗ₜ[ℂ] sl2E 0)) +
          (2 : ℂ) • (sl2F 1 ⊗ₜ[ℂ] (sl2H 0 * sl2E 0)) +
          (sl2H 0 * sl2F 0) ⊗ₜ[ℂ] (sl2H 0 * sl2E 0) +
          (sl2F 0 * sl2H 0) ⊗ₜ[ℂ] (sl2H 0 * sl2E 0))
      = -(comm (sl2H 1) (sl2F 1) ⊗ₜ[ℂ] sl2E 0) -
          sl2F 0 ⊗ₜ[ℂ] comm (sl2H 1) (sl2E 1) +
          ((sl2H 1 * sl2F 0) ⊗ₜ[ℂ] sl2E 0 +
            (sl2F 0 * sl2H 1) ⊗ₜ[ℂ] sl2E 0 -
            (2 : ℂ) • ((sl2F 0 * sl2H 1) ⊗ₜ[ℂ] sl2E 0)) +
          (-(sl2F 0 ⊗ₜ[ℂ] (sl2H 1 * sl2E 0)) -
            sl2F 0 ⊗ₜ[ℂ] (sl2E 0 * sl2H 1) +
            (2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] (sl2E 0 * sl2H 1))) -
          (2 : ℂ) • ((sl2H 0 * sl2F 0) ⊗ₜ[ℂ] sl2E 1) +
          (2 : ℂ) • (sl2F 1 ⊗ₜ[ℂ] (sl2H 0 * sl2E 0)) -
          (sl2H 0 * sl2F 0) ⊗ₜ[ℂ] (sl2E 0 * sl2H 0) +
          (sl2F 0 * sl2H 0) ⊗ₜ[ℂ] (sl2H 0 * sl2E 0) := by abel
    _ = _ := by rw [h_recombine1, h_recombine2]; abel

private lemma delta_comm_Hdiag_off :
    comm (sl2H 1 ⊗ₜ[ℂ] (1 : YangianSl2) + sl2H 0 ⊗ₜ[ℂ] sl2H 0 +
        (1 : YangianSl2) ⊗ₜ[ℂ] sl2H 1)
      (-((2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] sl2E 1)) +
        comm (sl2H 1) (sl2F 0) ⊗ₜ[ℂ] sl2E 0 -
        sl2F 0 ⊗ₜ[ℂ] (sl2E 0 * sl2H 0 + sl2H 0 * sl2E 0)) =
      (2 : ℂ) • comm (sl2F 0 ⊗ₜ[ℂ] sl2E 0)
        (sl2H 2 ⊗ₜ[ℂ] (1 : YangianSl2) + (1 : YangianSl2) ⊗ₜ[ℂ] sl2H 2 +
          sl2H 0 ⊗ₜ[ℂ] sl2H 1 + sl2H 1 ⊗ₜ[ℂ] sl2H 0) := by
  have hh0_h1f0 : comm (sl2H 0) (comm (sl2H 1) (sl2F 0)) =
      -((2 : ℂ) • comm (sl2H 1) (sl2F 0)) := by
    rw [comm_h1_f0, comm_sub_right, comm_neg_right, comm_smul_right, comm_h0_f 1,
      comm_add_right, comm_mul_right, comm_mul_right, comm_h 0 0, comm_h0_f 0,
      zero_mul, mul_zero, add_zero, zero_add, mul_neg, neg_mul,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      smul_neg, smul_sub, smul_add]
    simp only [two_c_smul]
    abel
  have hh1_h1f0 : comm (sl2H 1) (comm (sl2H 1) (sl2F 0)) =
      -((2 : ℂ) • comm (sl2H 1) (sl2F 1)) -
        (sl2H 0 * comm (sl2H 1) (sl2F 0) + comm (sl2H 1) (sl2F 0) * sl2H 0) := by
    conv_lhs => rw [comm_h1_f0]
    rw [comm_sub_right, comm_neg_right, comm_smul_right, comm_add_right,
      comm_mul_right, comm_mul_right, comm_h 1 0, zero_mul, mul_zero, add_zero, zero_add]
  have hh1_anti : comm (sl2H 1) (sl2E 0 * sl2H 0 + sl2H 0 * sl2E 0) =
      comm (sl2H 1) (sl2E 0) * sl2H 0 + sl2H 0 * comm (sl2H 1) (sl2E 0) := by
    rw [comm_add_right, comm_mul_right, comm_mul_right, comm_h 1 0,
      mul_zero, zero_mul, add_zero, zero_add]
  have hd1 : comm (sl2H 1 ⊗ₜ[ℂ] (1 : YangianSl2) + sl2H 0 ⊗ₜ[ℂ] sl2H 0 +
      (1 : YangianSl2) ⊗ₜ[ℂ] sl2H 1) (sl2F 0 ⊗ₜ[ℂ] sl2E 1) =
      comm (sl2H 1) (sl2F 0) ⊗ₜ[ℂ] sl2E 1 +
        sl2F 0 ⊗ₜ[ℂ] comm (sl2H 1) (sl2E 1) -
        (2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] (sl2H 0 * sl2E 1)) +
        (2 : ℂ) • ((sl2F 0 * sl2H 0) ⊗ₜ[ℂ] sl2E 1) := by
    have ha : comm (sl2H 0 ⊗ₜ[ℂ] sl2H 0) (sl2F 0 ⊗ₜ[ℂ] sl2E 1) =
        -((2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] (sl2H 0 * sl2E 1))) +
          (2 : ℂ) • ((sl2F 0 * sl2H 0) ⊗ₜ[ℂ] sl2E 1) := by
      rw [comm_tmul_left, comm_h0_f 0, comm_h0_e 1,
        TensorProduct.neg_tmul, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    simp only [comm_add_left, comm_tmul_left_one, comm_tmul_right_one, ha]
    abel
  have hd2 : comm (sl2H 1 ⊗ₜ[ℂ] (1 : YangianSl2) + sl2H 0 ⊗ₜ[ℂ] sl2H 0 +
      (1 : YangianSl2) ⊗ₜ[ℂ] sl2H 1) (comm (sl2H 1) (sl2F 0) ⊗ₜ[ℂ] sl2E 0) =
      -((2 : ℂ) • (comm (sl2H 1) (sl2F 1) ⊗ₜ[ℂ] sl2E 0)) +
        (2 : ℂ) • (comm (sl2H 1) (sl2F 0) ⊗ₜ[ℂ] sl2E 1) +
        comm (sl2H 1) (sl2F 0) ⊗ₜ[ℂ] (sl2E 0 * sl2H 0 + sl2H 0 * sl2E 0) -
        (2 : ℂ) • (comm (sl2H 1) (sl2F 0) ⊗ₜ[ℂ] (sl2H 0 * sl2E 0)) -
        (sl2H 0 * comm (sl2H 1) (sl2F 0)) ⊗ₜ[ℂ] sl2E 0 +
        (comm (sl2H 1) (sl2F 0) * sl2H 0) ⊗ₜ[ℂ] sl2E 0 := by
    have ha : comm (sl2H 0 ⊗ₜ[ℂ] sl2H 0) (comm (sl2H 1) (sl2F 0) ⊗ₜ[ℂ] sl2E 0) =
        -((2 : ℂ) • (comm (sl2H 1) (sl2F 0) ⊗ₜ[ℂ] (sl2H 0 * sl2E 0))) +
          (2 : ℂ) • ((comm (sl2H 1) (sl2F 0) * sl2H 0) ⊗ₜ[ℂ] sl2E 0) := by
      rw [comm_tmul_left, hh0_h1f0, comm_h0_e 0,
        TensorProduct.neg_tmul, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    rw [comm_add_left, comm_add_left, comm_tmul_left_one, comm_tmul_right_one,
      hh1_h1f0, comm_h1_e0, ha]
    simp only [comm, two_c_smul,
      TensorProduct.sub_tmul, TensorProduct.add_tmul, TensorProduct.neg_tmul,
      TensorProduct.tmul_add]
    abel
  have hd3 : comm (sl2H 1 ⊗ₜ[ℂ] (1 : YangianSl2) + sl2H 0 ⊗ₜ[ℂ] sl2H 0 +
      (1 : YangianSl2) ⊗ₜ[ℂ] sl2H 1)
      (sl2F 0 ⊗ₜ[ℂ] (sl2E 0 * sl2H 0 + sl2H 0 * sl2E 0)) =
      comm (sl2H 1) (sl2F 0) ⊗ₜ[ℂ] (sl2E 0 * sl2H 0 + sl2H 0 * sl2E 0) +
        sl2F 0 ⊗ₜ[ℂ] (comm (sl2H 1) (sl2E 0) * sl2H 0 + sl2H 0 * comm (sl2H 1) (sl2E 0)) -
        (2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] (sl2H 0 * (sl2E 0 * sl2H 0 + sl2H 0 * sl2E 0))) +
        (2 : ℂ) • ((sl2F 0 * sl2H 0) ⊗ₜ[ℂ] (sl2E 0 * sl2H 0 + sl2H 0 * sl2E 0)) := by
    have hh0_anti : comm (sl2H 0) (sl2E 0 * sl2H 0 + sl2H 0 * sl2E 0) =
        (2 : ℂ) • (sl2E 0 * sl2H 0 + sl2H 0 * sl2E 0) := by
      rw [comm_add_right, comm_mul_right, comm_mul_right, comm_h0_e 0, comm_h 0 0,
        mul_zero, zero_mul, add_zero, zero_add,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add]
    have ha : comm (sl2H 0 ⊗ₜ[ℂ] sl2H 0)
        (sl2F 0 ⊗ₜ[ℂ] (sl2E 0 * sl2H 0 + sl2H 0 * sl2E 0)) =
        -((2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] (sl2H 0 * (sl2E 0 * sl2H 0 + sl2H 0 * sl2E 0)))) +
          (2 : ℂ) • ((sl2F 0 * sl2H 0) ⊗ₜ[ℂ] (sl2E 0 * sl2H 0 + sl2H 0 * sl2E 0)) := by
      rw [comm_tmul_left, comm_h0_f 0, hh0_anti,
        TensorProduct.neg_tmul, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    simp only [comm_add_left, comm_tmul_left_one, comm_tmul_right_one, hh1_anti, ha]
    abel
  rw [comm_sub_right, comm_add_right, comm_neg_right, comm_smul_right,
    hd1, hd2, hd3, delta_comm_C_diag]
  have h_e0_h0 : sl2E 0 * sl2H 0 = sl2H 0 * sl2E 0 - (2 : ℂ) • sl2E 0 := by
    have h0 := sl2H_zero_comm_sl2E 0; rw [two_c_smul] at h0 ⊢
    calc sl2E 0 * sl2H 0 = sl2H 0 * sl2E 0 - (sl2H 0 * sl2E 0 - sl2E 0 * sl2H 0) := by abel
      _ = _ := by rw [h0]
  have h_h0_f0 : sl2H 0 * sl2F 0 = sl2F 0 * sl2H 0 - (2 : ℂ) • sl2F 0 := by
    have h0 := comm_h0_f 0; simp only [comm] at h0; rw [two_c_smul] at h0 ⊢
    calc sl2H 0 * sl2F 0 = sl2F 0 * sl2H 0 + (sl2H 0 * sl2F 0 - sl2F 0 * sl2H 0) := by abel
      _ = _ := by rw [h0]; abel
  have h_h0_f1 : sl2H 0 * sl2F 1 = sl2F 1 * sl2H 0 - (2 : ℂ) • sl2F 1 := by
    have h0 := comm_h0_f 1; simp only [comm] at h0; rw [two_c_smul] at h0 ⊢
    calc sl2H 0 * sl2F 1 = sl2F 1 * sl2H 0 + (sl2H 0 * sl2F 1 - sl2F 1 * sl2H 0) := by abel
      _ = _ := by rw [h0]; abel
  have h_e1_h0 : sl2E 1 * sl2H 0 = sl2H 0 * sl2E 1 - (2 : ℂ) • sl2E 1 := by
    have h0 := sl2H_zero_comm_sl2E 1; rw [two_c_smul] at h0 ⊢
    calc sl2E 1 * sl2H 0 = sl2H 0 * sl2E 1 - (sl2H 0 * sl2E 1 - sl2E 1 * sl2H 0) := by abel
      _ = _ := by rw [h0]
  rw [comm_h1_e0, comm_h1_f0]
  simp only [two_c_smul, TensorProduct.sub_tmul, TensorProduct.add_tmul,
    TensorProduct.tmul_sub, TensorProduct.tmul_add,
    TensorProduct.neg_tmul, mul_assoc,
    mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg]
  have h_e0_h0sq : sl2E 0 * (sl2H 0 * sl2H 0) =
      sl2H 0 * (sl2H 0 * sl2E 0) - (4 : ℂ) • (sl2H 0 * sl2E 0) + (4 : ℂ) • sl2E 0 := by
    calc sl2E 0 * (sl2H 0 * sl2H 0) = (sl2E 0 * sl2H 0) * sl2H 0 := (mul_assoc _ _ _).symm
      _ = (sl2H 0 * sl2E 0 - (2 : ℂ) • sl2E 0) * sl2H 0 := by rw [h_e0_h0]
      _ = sl2H 0 * (sl2E 0 * sl2H 0) - (2 : ℂ) • (sl2E 0 * sl2H 0) := by
            rw [sub_mul, Algebra.smul_mul_assoc, mul_assoc]
      _ = sl2H 0 * (sl2H 0 * sl2E 0 - (2 : ℂ) • sl2E 0) -
            (2 : ℂ) • (sl2H 0 * sl2E 0 - (2 : ℂ) • sl2E 0) := by rw [h_e0_h0]
      _ = _ := by
            rw [mul_sub, Algebra.mul_smul_comm, smul_sub,
              show (4 : ℂ) = (2 : ℂ) + (2 : ℂ) by norm_num, add_smul,
              two_c_smul, smul_smul]
            norm_num
            abel
  rw [h_e0_h0, h_e0_h0sq, h_h0_f0, h_h0_f1, h_e1_h0]
  simp only [two_c_smul, TensorProduct.sub_tmul, TensorProduct.add_tmul,
    TensorProduct.tmul_sub, TensorProduct.tmul_add,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    mul_sub, mul_add, ← mul_assoc]
  rw [h_h0_f0]
  have h_four_c_smul (x : YangianSl2) : (4 : ℂ) • x = x + x + (x + x) := by
    rw [show (4 : ℂ) = (2 : ℂ) + (2 : ℂ) by norm_num, add_smul, two_c_smul]
  simp only [two_c_smul, h_four_c_smul, add_mul,
    TensorProduct.sub_tmul, TensorProduct.add_tmul, sub_mul, mul_assoc]
  abel

private lemma delta_comm_C_off :
    comm (sl2F 0 ⊗ₜ[ℂ] sl2E 0)
      (-((2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] sl2E 1)) +
        comm (sl2H 1) (sl2F 0) ⊗ₜ[ℂ] sl2E 0 -
        sl2F 0 ⊗ₜ[ℂ] (sl2E 0 * sl2H 0 + sl2H 0 * sl2E 0)) = 0 := by
  have hc1 : comm (sl2F 0 ⊗ₜ[ℂ] sl2E 0) (sl2F 0 ⊗ₜ[ℂ] sl2E 1) =
      -((sl2F 0 ^ 2) ⊗ₜ[ℂ] (sl2E 0 ^ 2)) := by
    rw [comm_tmul_left, comm_self, TensorProduct.zero_tmul, zero_add,
      comm_anticomm (sl2E 0), comm_e1_e0, ← sq, TensorProduct.tmul_neg]
  have hc2 : comm (sl2F 0 ⊗ₜ[ℂ] sl2E 0) (comm (sl2H 1) (sl2F 0) ⊗ₜ[ℂ] sl2E 0) =
      -((6 : ℂ) • ((sl2F 0 ^ 2) ⊗ₜ[ℂ] (sl2E 0 ^ 2))) := by
    have h_f0_h1f0 : comm (sl2F 0) (comm (sl2H 1) (sl2F 0)) =
        -((6 : ℂ) • (sl2F 0 ^ 2)) := by
      rw [comm_h1_f0, comm_sub_right, comm_neg_right, comm_smul_right,
        comm_anticomm (sl2F 0) (sl2F 1), comm_f1_f0, neg_neg,
        comm_add_right, comm_mul_right, comm_mul_right,
        comm_anticomm (sl2F 0) (sl2H 0), comm_h0_f 0, neg_neg, comm_self,
        mul_zero, zero_mul, add_zero, zero_add,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← sq, two_c_smul]
      rw [show (6 : ℂ) = (2 : ℂ) + (2 : ℂ) + (2 : ℂ) by norm_num, add_smul, add_smul,
        two_c_smul]
      abel
    rw [comm_tmul_left, comm_self, TensorProduct.tmul_zero, add_zero,
      h_f0_h1f0, ← sq, TensorProduct.neg_tmul, TensorProduct.smul_tmul']
  have hc3 : comm (sl2F 0 ⊗ₜ[ℂ] sl2E 0)
      (sl2F 0 ⊗ₜ[ℂ] (sl2E 0 * sl2H 0 + sl2H 0 * sl2E 0)) =
      -((4 : ℂ) • ((sl2F 0 ^ 2) ⊗ₜ[ℂ] (sl2E 0 ^ 2))) := by
    have h_e0_anti : comm (sl2E 0) (sl2E 0 * sl2H 0 + sl2H 0 * sl2E 0) =
        -((4 : ℂ) • (sl2E 0 ^ 2)) := by
      have h_e0_h0 : comm (sl2E 0) (sl2H 0) = -((2 : ℂ) • sl2E 0) := by
        rw [comm_anticomm, comm_h0_e 0]
      rw [comm_add_right, comm_mul_right, comm_mul_right, comm_self, h_e0_h0,
        mul_zero, zero_mul, add_zero, zero_add,
        mul_neg, neg_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← sq,
        two_c_smul]
      rw [show (4 : ℂ) = (2 : ℂ) + (2 : ℂ) by norm_num, add_smul, two_c_smul]
      abel
    rw [comm_tmul_left, comm_self, TensorProduct.zero_tmul, zero_add,
      h_e0_anti, ← sq, TensorProduct.tmul_neg, TensorProduct.tmul_smul]
  rw [comm_sub_right, comm_add_right, comm_neg_right, comm_smul_right,
    hc1, hc2, hc3, smul_neg, neg_neg, TensorProduct.smul_tmul']
  rw [show (6 : ℂ) = (2 : ℂ) + (4 : ℂ) by norm_num, add_smul, TensorProduct.smul_tmul']
  abel_nf

private lemma delta_hh1_h2 :
    let e1 := ((1 : ℂ) / 2) • (deltaT * deltaE0 - deltaE0 * deltaT)
    let e2 := ((1 : ℂ) / 2) • (deltaT * e1 - e1 * deltaT)
    let h1 := e1 * deltaF0 - deltaF0 * e1
    let h2 := e2 * deltaF0 - deltaF0 * e2
    h1 * h2 = h2 * h1 := by
  apply sub_eq_zero.mp
  change comm (comm (((1 : ℂ) / 2) • comm deltaT deltaE0) deltaF0)
    (comm (((1 : ℂ) / 2) • comm deltaT (((1 : ℂ) / 2) • comm deltaT deltaE0)) deltaF0) = 0
  have hh1 : comm (((1 : ℂ) / 2) • comm deltaT deltaE0) deltaF0 = deltaH1 := by
    have h := sub_eq_iff_eq_add.mp delta_ht_eq
    exact h.trans delta_h1_eq
  rw [hh1, delta_h2_eq]
  change comm
    ((sl2H 1 ⊗ₜ[ℂ] (1 : YangianSl2) + sl2H 0 ⊗ₜ[ℂ] sl2H 0 + (1 : YangianSl2) ⊗ₜ[ℂ] sl2H 1) -
      (2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] sl2E 0))
    ((sl2H 2 ⊗ₜ[ℂ] (1 : YangianSl2) + (1 : YangianSl2) ⊗ₜ[ℂ] sl2H 2 +
        sl2H 0 ⊗ₜ[ℂ] sl2H 1 + sl2H 1 ⊗ₜ[ℂ] sl2H 0) +
      (-((2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] sl2E 1)) +
        comm (sl2H 1) (sl2F 0) ⊗ₜ[ℂ] sl2E 0 -
        sl2F 0 ⊗ₜ[ℂ] (sl2E 0 * sl2H 0 + sl2H 0 * sl2E 0))) = 0
  let off := -((2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] sl2E 1)) +
    comm (sl2H 1) (sl2F 0) ⊗ₜ[ℂ] sl2E 0 -
    sl2F 0 ⊗ₜ[ℂ] (sl2E 0 * sl2H 0 + sl2H 0 * sl2E 0)
  change comm _ (_ + off) = 0
  rw [comm_sub_left, comm_smul_left,
    comm_add_right _ _ off, comm_add_right _ _ off,
    delta_comm_Hdiag_diag, delta_comm_Hdiag_off, delta_comm_C_diag, delta_comm_C_off,
    add_zero, zero_add, sub_self]

/-- The Drinfeld–Levendorskii–Guay coproduct homomorphism
$\Delta : Y(\mathfrak{sl}_2) \to Y(\mathfrak{sl}_2) \otimes_{\mathbb{C}} Y(\mathfrak{sl}_2)$
constructed unconditionally via `Yangian.liftSl2FromLow`. -/
noncomputable def sl2Coproduct : YangianSl2 →ₐ[ℂ] YangianSl2 ⊗[ℂ] YangianSl2 :=
  liftSl2FromLow deltaE0 deltaF0 deltaH0 deltaT
    delta_comm_h0_t delta_comm_h0_e0 delta_comm_h0_f0
    delta_comm_e0_f0 delta_ht_eq delta_e1_e0 delta_f1_f0 delta_hh1_h2

@[simp]
theorem sl2Coproduct_sl2E_zero :
    sl2Coproduct (sl2E 0) = sl2E 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] sl2E 0 :=
  (liftSl2FromLow_sl2E_zero _ _ _ _ _ _ _ _ _ _ _ _).trans rfl

@[simp]
theorem sl2Coproduct_sl2F_zero :
    sl2Coproduct (sl2F 0) = sl2F 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] sl2F 0 :=
  (liftSl2FromLow_sl2F_zero _ _ _ _ _ _ _ _ _ _ _ _).trans rfl

@[simp]
theorem sl2Coproduct_sl2H_zero :
    sl2Coproduct (sl2H 0) = sl2H 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] sl2H 0 :=
  (liftSl2FromLow_sl2H_zero _ _ _ _ _ _ _ _ _ _ _ _).trans rfl

@[simp]
theorem sl2Coproduct_sl2H_one :
    sl2Coproduct (sl2H 1) =
      sl2H 1 ⊗ₜ[ℂ] 1 + sl2H 0 ⊗ₜ[ℂ] sl2H 0 + 1 ⊗ₜ[ℂ] sl2H 1 -
        (2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] sl2E 0) :=
  (liftSl2FromLow_sl2H_one _ _ _ _ _ _ _ _ _ _ _ _).trans delta_h1_eq

@[simp]
theorem sl2Coproduct_sl2E_one :
    sl2Coproduct (sl2E 1) =
      sl2E 1 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] sl2E 1 + sl2H 0 ⊗ₜ[ℂ] sl2E 0 :=
  (liftSl2FromLow_sl2E_one _ _ _ _ _ _ _ _ _ _ _ _).trans delta_e1_eq

@[simp]
theorem sl2Coproduct_sl2F_one :
    sl2Coproduct (sl2F 1) =
      sl2F 1 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] sl2F 1 + sl2F 0 ⊗ₜ[ℂ] sl2H 0 :=
  (liftSl2FromLow_sl2F_one _ _ _ _ _ _ _ _ _ _ _ _).trans delta_f1_eq

/-- Coassociativity of `sl2Coproduct`. -/
theorem sl2Coproduct_coassoc :
    (Algebra.TensorProduct.assoc ℂ ℂ ℂ YangianSl2 YangianSl2 YangianSl2).toAlgHom.comp
        ((Algebra.TensorProduct.map sl2Coproduct (.id ℂ YangianSl2)).comp sl2Coproduct) =
      (Algebra.TensorProduct.map (.id ℂ YangianSl2) sl2Coproduct).comp sl2Coproduct := by
  refine sl2_hom_ext_lowGenerators ?_ ?_ ?_ ?_
  · change (Algebra.TensorProduct.assoc ℂ ℂ ℂ YangianSl2 YangianSl2 YangianSl2)
        ((Algebra.TensorProduct.map sl2Coproduct (.id ℂ YangianSl2)) (sl2Coproduct (sl2E 0))) =
      (Algebra.TensorProduct.map (.id ℂ YangianSl2) sl2Coproduct) (sl2Coproduct (sl2E 0))
    simp only [sl2Coproduct_sl2E_zero, map_add, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, map_one, Algebra.TensorProduct.one_def,
      TensorProduct.add_tmul, TensorProduct.tmul_add,
      Algebra.TensorProduct.assoc_tmul]
    abel
  · change (Algebra.TensorProduct.assoc ℂ ℂ ℂ YangianSl2 YangianSl2 YangianSl2)
        ((Algebra.TensorProduct.map sl2Coproduct (.id ℂ YangianSl2)) (sl2Coproduct (sl2F 0))) =
      (Algebra.TensorProduct.map (.id ℂ YangianSl2) sl2Coproduct) (sl2Coproduct (sl2F 0))
    simp only [sl2Coproduct_sl2F_zero, map_add, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, map_one, Algebra.TensorProduct.one_def,
      TensorProduct.add_tmul, TensorProduct.tmul_add,
      Algebra.TensorProduct.assoc_tmul]
    abel
  · change (Algebra.TensorProduct.assoc ℂ ℂ ℂ YangianSl2 YangianSl2 YangianSl2)
        ((Algebra.TensorProduct.map sl2Coproduct (.id ℂ YangianSl2)) (sl2Coproduct (sl2H 0))) =
      (Algebra.TensorProduct.map (.id ℂ YangianSl2) sl2Coproduct) (sl2Coproduct (sl2H 0))
    simp only [sl2Coproduct_sl2H_zero, map_add, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, map_one, Algebra.TensorProduct.one_def,
      TensorProduct.add_tmul, TensorProduct.tmul_add,
      Algebra.TensorProduct.assoc_tmul]
    abel
  · change (Algebra.TensorProduct.assoc ℂ ℂ ℂ YangianSl2 YangianSl2 YangianSl2)
        ((Algebra.TensorProduct.map sl2Coproduct (.id ℂ YangianSl2)) (sl2Coproduct (sl2H 1))) =
      (Algebra.TensorProduct.map (.id ℂ YangianSl2) sl2Coproduct) (sl2Coproduct (sl2H 1))
    simp only [sl2Coproduct_sl2H_one, map_sub, map_add, map_smul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, Algebra.TensorProduct.one_def,
      sl2Coproduct_sl2H_zero, sl2Coproduct_sl2E_zero, sl2Coproduct_sl2F_zero,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
      TensorProduct.add_tmul, TensorProduct.tmul_add,
      Algebra.TensorProduct.assoc_tmul, smul_add]
    rw [← TensorProduct.smul_tmul', map_smul, Algebra.TensorProduct.assoc_tmul]
    abel

end Coproduct

section TensorModule

/-- Canonical `ℂ`-algebra action of `YangianSl2` on `M ⊗[ℂ] N` induced by `sl2Coproduct` and
`TauCeti.BialgebraModule.tensorPairAction`. -/
@[expose]
noncomputable def sl2TensorAction
    (M : Type u) (N : Type v) [AddCommGroup M] [Module ℂ M] [Module YangianSl2 M]
    [IsScalarTower ℂ YangianSl2 M] [AddCommGroup N] [Module ℂ N] [Module YangianSl2 N]
    [IsScalarTower ℂ YangianSl2 N] :
    YangianSl2 →ₐ[ℂ] Module.End ℂ (M ⊗[ℂ] N) :=
  (TauCeti.BialgebraModule.tensorPairAction ℂ M N).comp sl2Coproduct

theorem sl2TensorAction_tmul
    (M : Type u) (N : Type v) [AddCommGroup M] [Module ℂ M] [Module YangianSl2 M]
    [IsScalarTower ℂ YangianSl2 M] [AddCommGroup N] [Module ℂ N] [Module YangianSl2 N]
    [IsScalarTower ℂ YangianSl2 N]
    (y : YangianSl2) (x : M ⊗[ℂ] N) :
    sl2TensorAction M N y x =
      TauCeti.BialgebraModule.tensorPairAction ℂ M N (sl2Coproduct y) x := rfl

/-- Bundled tensor product of two `YangianSl2`-modules over `ℂ`, carrying canonical
`Module YangianSl2` and `IsScalarTower ℂ YangianSl2` instances via `sl2TensorAction`. -/
@[ext]
structure Sl2Tensor (M : Type u) (N : Type v) [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] : Type (max u v) where
  /-- The underlying tensor product vector in `M ⊗[ℂ] N`. -/
  toTensor : M ⊗[ℂ] N

namespace Sl2Tensor

section BasicInstances

variable {M : Type u} {N : Type v} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N]

noncomputable instance : AddCommGroup (Sl2Tensor M N) where
  add x y := ⟨x.toTensor + y.toTensor⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toTensor⟩
  sub x y := ⟨x.toTensor - y.toTensor⟩
  add_assoc x y z := congrArg mk (add_assoc x.toTensor y.toTensor z.toTensor)
  zero_add x := congrArg mk (zero_add x.toTensor)
  add_zero x := congrArg mk (add_zero x.toTensor)
  nsmul n x := ⟨n • x.toTensor⟩
  zsmul n x := ⟨n • x.toTensor⟩
  neg_add_cancel x := congrArg mk (neg_add_cancel x.toTensor)
  add_comm x y := congrArg mk (add_comm x.toTensor y.toTensor)
  sub_eq_add_neg x y := congrArg mk (sub_eq_add_neg x.toTensor y.toTensor)
  nsmul_zero x := congrArg mk (zero_nsmul x.toTensor)
  nsmul_succ n x := congrArg mk (succ_nsmul x.toTensor n)
  zsmul_zero' x := congrArg mk (zero_zsmul x.toTensor)
  zsmul_succ' n x := congrArg mk (SubNegMonoid.zsmul_succ' n x.toTensor)
  zsmul_neg' n x := congrArg mk (SubNegMonoid.zsmul_neg' n x.toTensor)

noncomputable instance : Module ℂ (Sl2Tensor M N) where
  smul c x := ⟨c • x.toTensor⟩
  one_smul x := congrArg mk (one_smul ℂ x.toTensor)
  mul_smul c d x := congrArg mk (mul_smul c d x.toTensor)
  smul_zero c := congrArg mk (smul_zero c)
  smul_add c x y := congrArg mk (smul_add c x.toTensor y.toTensor)
  add_smul c d x := congrArg mk (add_smul c d x.toTensor)
  zero_smul x := congrArg mk (zero_smul ℂ x.toTensor)

/-- Canonical `ℂ`-linear equivalence identifying `Sl2Tensor M N` with `M ⊗[ℂ] N`. -/
@[expose]
def tensorEquiv : Sl2Tensor M N ≃ₗ[ℂ] M ⊗[ℂ] N where
  toFun := toTensor
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pure tensor constructor `m ⊗ₜ[ℂ] n` inside `Sl2Tensor M N`. -/
@[expose]
noncomputable def tmul (m : M) (n : N) : Sl2Tensor M N :=
  ⟨m ⊗ₜ[ℂ] n⟩

@[simp]
theorem tensorEquiv_tmul (m : M) (n : N) :
    tensorEquiv (tmul m n) = m ⊗ₜ[ℂ] n := rfl

@[simp]
theorem tensorEquiv_symm_tmul (m : M) (n : N) :
    (tensorEquiv (M := M) (N := N)).symm (m ⊗ₜ[ℂ] n) = tmul m n := rfl

theorem add_tmul (m₁ m₂ : M) (n : N) :
    tmul (m₁ + m₂) n = tmul m₁ n + tmul m₂ n :=
  congrArg mk (TensorProduct.add_tmul m₁ m₂ n)

theorem tmul_add (m : M) (n₁ n₂ : N) :
    tmul m (n₁ + n₂) = tmul m n₁ + tmul m n₂ :=
  congrArg mk (TensorProduct.tmul_add m n₁ n₂)

@[simp]
theorem zero_tmul (n : N) : tmul (0 : M) n = 0 :=
  Sl2Tensor.ext (by dsimp [tmul]; exact TensorProduct.zero_tmul (R := ℂ) M n)

@[simp]
theorem tmul_zero (m : M) : tmul m (0 : N) = 0 :=
  Sl2Tensor.ext (by dsimp [tmul]; exact TensorProduct.tmul_zero (R := ℂ) N m)

theorem smul_tmul' (c : ℂ) (m : M) (n : N) :
    c • tmul m n = tmul (c • m) n :=
  congrArg mk (TensorProduct.smul_tmul' c m n).symm

theorem tmul_smul (c : ℂ) (m : M) (n : N) :
    tmul m (c • n) = c • tmul m n :=
  congrArg mk (TensorProduct.tmul_smul c m n)

theorem neg_tmul (m : M) (n : N) :
    tmul (-m) n = -tmul m n :=
  congrArg mk (TensorProduct.neg_tmul m n)

theorem tmul_neg (m : M) (n : N) :
    tmul m (-n) = -tmul m n :=
  congrArg mk (TensorProduct.tmul_neg m n)

@[elab_as_elim]
theorem inductionOn {P : Sl2Tensor M N → Prop} (x : Sl2Tensor M N)
    (htmul : ∀ m n, P (tmul m n)) (hadd : ∀ x y, P x → P y → P (x + y)) : P x := by
  rcases x with ⟨t⟩
  induction t using TensorProduct.inductionOn with
  | tmul m n => exact htmul m n
  | add x y hx hy => exact hadd ⟨x⟩ ⟨y⟩ hx hy

/-- Basis on `Sl2Tensor M N` induced by bases of `M` and `N`. -/
noncomputable def basis {ι₁ ι₂ : Type*}
    (b₁ : Module.Basis ι₁ ℂ M) (b₂ : Module.Basis ι₂ ℂ N) :
    Module.Basis (ι₁ × ι₂) ℂ (Sl2Tensor M N) :=
  (b₁.tensorProduct b₂).map (tensorEquiv (M := M) (N := N)).symm

@[simp]
theorem basis_apply {ι₁ ι₂ : Type*}
    (b₁ : Module.Basis ι₁ ℂ M) (b₂ : Module.Basis ι₂ ℂ N) (i : ι₁) (j : ι₂) :
    basis b₁ b₂ (i, j) = tmul (b₁ i) (b₂ j) := by
  simp [basis, Module.Basis.tensorProduct_apply, tmul]

end BasicInstances

section YangianAction

variable {M : Type u} {N : Type v} [AddCommGroup M] [Module ℂ M] [Module YangianSl2 M]
  [IsScalarTower ℂ YangianSl2 M] [AddCommGroup N] [Module ℂ N] [Module YangianSl2 N]
  [IsScalarTower ℂ YangianSl2 N]

noncomputable instance : Module YangianSl2 (Sl2Tensor M N) where
  smul y x := ⟨sl2TensorAction M N y x.toTensor⟩
  one_smul x := by
    apply Sl2Tensor.ext
    change sl2TensorAction M N 1 x.toTensor = x.toTensor
    simp
  mul_smul y₁ y₂ x := by
    apply Sl2Tensor.ext
    change sl2TensorAction M N (y₁ * y₂) x.toTensor =
      sl2TensorAction M N y₁ (sl2TensorAction M N y₂ x.toTensor)
    simp [map_mul, mul_apply_eq_comp]
  smul_zero y := by
    apply Sl2Tensor.ext
    change sl2TensorAction M N y 0 = 0
    simp
  smul_add y x₁ x₂ := by
    apply Sl2Tensor.ext
    change sl2TensorAction M N y (x₁.toTensor + x₂.toTensor) =
      sl2TensorAction M N y x₁.toTensor + sl2TensorAction M N y x₂.toTensor
    simp
  add_smul y₁ y₂ x := by
    apply Sl2Tensor.ext
    change sl2TensorAction M N (y₁ + y₂) x.toTensor =
      sl2TensorAction M N y₁ x.toTensor + sl2TensorAction M N y₂ x.toTensor
    simp
  zero_smul x := by
    apply Sl2Tensor.ext
    change sl2TensorAction M N 0 x.toTensor = 0
    simp

instance : IsScalarTower ℂ YangianSl2 (Sl2Tensor M N) where
  smul_assoc c y x := by
    apply Sl2Tensor.ext
    change sl2TensorAction M N (c • y) x.toTensor = c • sl2TensorAction M N y x.toTensor
    rw [map_smul, LinearMap.smul_apply]

theorem tensorEquiv_smul (y : YangianSl2) (x : Sl2Tensor M N) :
    tensorEquiv (y • x) = sl2TensorAction M N y (tensorEquiv x) := rfl

theorem smul_tmul (y : YangianSl2) (m : M) (n : N) :
    y • tmul m n =
      (tensorEquiv (M := M) (N := N)).symm (sl2TensorAction M N y (m ⊗ₜ[ℂ] n)) := rfl

@[simp]
theorem sl2E_zero_tmul (m : M) (n : N) :
    sl2E 0 • tmul m n = tmul (sl2E 0 • m) n + tmul m (sl2E 0 • n) := by
  apply tensorEquiv.injective
  rw [tensorEquiv_smul, tensorEquiv_tmul, sl2TensorAction_tmul, sl2Coproduct_sl2E_zero,
    map_add, LinearMap.add_apply, TauCeti.BialgebraModule.tensorPairAction_tmul,
    TauCeti.BialgebraModule.tensorPairAction_tmul, one_smul, one_smul,
    map_add, tensorEquiv_tmul, tensorEquiv_tmul]

@[simp]
theorem sl2F_zero_tmul (m : M) (n : N) :
    sl2F 0 • tmul m n = tmul (sl2F 0 • m) n + tmul m (sl2F 0 • n) := by
  apply tensorEquiv.injective
  rw [tensorEquiv_smul, tensorEquiv_tmul, sl2TensorAction_tmul, sl2Coproduct_sl2F_zero,
    map_add, LinearMap.add_apply, TauCeti.BialgebraModule.tensorPairAction_tmul,
    TauCeti.BialgebraModule.tensorPairAction_tmul, one_smul, one_smul,
    map_add, tensorEquiv_tmul, tensorEquiv_tmul]

@[simp]
theorem sl2H_zero_tmul (m : M) (n : N) :
    sl2H 0 • tmul m n = tmul (sl2H 0 • m) n + tmul m (sl2H 0 • n) := by
  apply tensorEquiv.injective
  rw [tensorEquiv_smul, tensorEquiv_tmul, sl2TensorAction_tmul, sl2Coproduct_sl2H_zero,
    map_add, LinearMap.add_apply, TauCeti.BialgebraModule.tensorPairAction_tmul,
    TauCeti.BialgebraModule.tensorPairAction_tmul, one_smul, one_smul,
    map_add, tensorEquiv_tmul, tensorEquiv_tmul]

@[simp]
theorem sl2H_one_tmul (m : M) (n : N) :
    sl2H 1 • tmul m n =
      tmul (sl2H 1 • m) n + tmul (sl2H 0 • m) (sl2H 0 • n) + tmul m (sl2H 1 • n) -
        (2 : ℂ) • tmul (sl2F 0 • m) (sl2E 0 • n) := by
  apply tensorEquiv.injective
  rw [tensorEquiv_smul, tensorEquiv_tmul, sl2TensorAction_tmul, sl2Coproduct_sl2H_one]
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, TauCeti.BialgebraModule.tensorPairAction_tmul, one_smul,
    tensorEquiv_tmul]

@[simp]
theorem sl2E_one_tmul (m : M) (n : N) :
    sl2E 1 • tmul m n =
      tmul (sl2E 1 • m) n + tmul m (sl2E 1 • n) + tmul (sl2H 0 • m) (sl2E 0 • n) := by
  apply tensorEquiv.injective
  rw [tensorEquiv_smul, tensorEquiv_tmul, sl2TensorAction_tmul, sl2Coproduct_sl2E_one]
  simp only [map_add, LinearMap.add_apply, TauCeti.BialgebraModule.tensorPairAction_tmul,
    one_smul, tensorEquiv_tmul]

@[simp]
theorem sl2F_one_tmul (m : M) (n : N) :
    sl2F 1 • tmul m n =
      tmul (sl2F 1 • m) n + tmul m (sl2F 1 • n) + tmul (sl2F 0 • m) (sl2H 0 • n) := by
  apply tensorEquiv.injective
  rw [tensorEquiv_smul, tensorEquiv_tmul, sl2TensorAction_tmul, sl2Coproduct_sl2F_one]
  simp only [map_add, LinearMap.add_apply, TauCeti.BialgebraModule.tensorPairAction_tmul,
    one_smul, tensorEquiv_tmul]

end YangianAction

end Sl2Tensor

end TensorModule

end Yangian
