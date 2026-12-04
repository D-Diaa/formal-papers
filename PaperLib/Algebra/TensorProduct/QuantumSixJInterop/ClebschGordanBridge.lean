/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.UqGl2.Tensor
public import PaperLib.Algebra.TensorProduct.Module
public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Recoupling
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace

import TauCeti.Algebra.Bialgebra.Module.TensorProduct
import TauCeti.QuantumGroups.QuantumInteger.Basic
import TauCeti.QuantumGroups.QuantumInteger.Factorial
import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Basic
import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Projection
import TauCeti.QuantumGroups.UqSl2.LadderModule.Basic
import TauCeti.QuantumGroups.UqSl2.TensorProduct
import TauCeti.QuantumGroups.UqSl2.Weights
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Bridge Between $U_q(\mathfrak{sl}_2)$ Clebsch--Gordan Recoupling and $U_q(\mathfrak{gl}_2)$ Tensor
Calculus

This module bridges three upstream developments under standard Lean axioms:

1. **Weight-space and recoupling compatibility for $U_q(\mathfrak{sl}_2)$ Clebsch--Gordan maps**:
   explicit weight eigenvalues of `clebschGordanInclusion`, `clebschGordanLeftInclusion`, and
   `clebschGordanRightInclusion`, compatibility of `clebschGordanRecouplingEquiv` with the
   bialgebra associator `BialgebraModule.assoc`, and closed-form spin-$1/2$ Clebsch--Gordan
   vectors for $L_1^\varepsilon \otimes L_1^\delta \cong L_2^{\varepsilon\delta} \oplus
   L_0^{\varepsilon\delta}$.
2. **Rank-one antisymmetric projectors, leg-trace identities, and Kronecker Koszul commutation**:
   idempotence, trace, rank-one outer-product factorization, and range characterization of
   `QuantumGroup.UqGl2.pMinus`; noncommutative two-leg and three-leg trace and transpose
   compatibility for `leg1`, `leg2`, `permMatrix`, `swapLeg`, `embed12`, `embed13Pair`, and
   `embed23Pair`; and the Kronecker algebra homomorphism `kroneckerAlgHom` transporting Koszul
   double-anticommutation of `koszulMatrixLeft` and `koszulMatrixRight` to two-leg and three-leg
   matrix algebras.
3. **Exact spin-$1/2$ singlet projector identification**:
   the $q$-deformed antisymmetrizer `qAntisymmetrizer q = -(q + q⁻¹)⁻¹ • heckeU q⁻¹` specializes
   at $q = 1$ to `pMinus`, is an idempotent rank-one projector with trace $1$ fixing the
   $q$-singlet coordinate vector `qSingletVec q`, and under the canonical tensor-product basis
   isomorphism `spinHalfTensorEndEquiv q ε δ` coincides identically with the $j = 1$
   Clebsch--Gordan singlet projector on $L_1^\varepsilon \otimes L_1^\delta$ at parameter
   $\delta q$.

## Main declarations

* `Algebra.QuantumSixJInterop.clebschGordanInclusion_weight_simp`,
  `Algebra.QuantumSixJInterop.clebschGordanLeftRight_recouplingEquiv`: weight-space action and
  triple-tensor recoupling coherence for `TauCeti.UqSl2`.
* `Algebra.QuantumSixJInterop.uqGl2_pMinus_idempotent_rankOne`,
  `Algebra.QuantumSixJInterop.uqGl2_leg1_leg2_tr12_compat`: rank-one projector structure of
  `pMinus` and two-leg / three-leg trace and embedding identities.
* `Algebra.QuantumSixJInterop.kroneckerAlgHom`,
  `Algebra.QuantumSixJInterop.koszulMatrixLeftRight_tensor_comm`,
  `Algebra.QuantumSixJInterop.koszulMatrixLeftRight_tensor_assoc`,
  `Algebra.QuantumSixJInterop.koszulMatrixLeftRight_threeLeg_comm`: Kronecker product algebra
  homomorphism and two-leg / three-leg Koszul commutation laws.
* `Algebra.QuantumSixJInterop.qAntisymmetrizer`,
  `Algebra.QuantumSixJInterop.spinHalfTensorEndEquiv`,
  `Algebra.QuantumSixJInterop.spinHalfTensorEndEquiv_singletProjector`,
  `Algebra.QuantumSixJInterop.spinHalfTensorEndEquiv_tripletProjector`,
  `Algebra.QuantumSixJInterop.spinHalfTensor_pMinus_singlet_bridge`,
  `Algebra.QuantumSixJInterop.spinHalfTensor_singlet_nondegenerate_witness`: exact identification
  of the spin-$1/2$ Clebsch--Gordan singlet and triplet projectors with `qAntisymmetrizer` and
  a concrete non-degenerate witness at $q = 2$.
-/

public section

open scoped TensorProduct Matrix

namespace Algebra.QuantumSixJInterop

open QuantumGroup.UqGl2 TauCeti TauCeti.UqSl2 TauCeti.BialgebraModule TauCeti.UqSl2.LadderModule

/-! ### 1. Weight-space formulas for Clebsch--Gordan inclusions -/

section ClebschGordanWeights

variable {q : ℂ} [Fact (q ≠ 0)] {m n p : ℕ} {ε δ ζ : ℤˣ}

private theorem natCast_sub_two_mul_fin (a b : ℕ) (j : Fin (min a b + 1)) :
    ((a + b - 2 * (j : ℕ) : ℕ) : ℤ) = (a : ℤ) + b - 2 * (j : ℕ) := by
  have hj : 2 * (j : ℕ) ≤ a + b := by omega
  omega

/-- The generator `k q` acts diagonally on the image of every ladder basis vector under
`clebschGordanInclusion hq j` with explicit weight `ε * δ * q ^ (m + n - 2j - 2l)`. -/
@[scoped simp]
theorem clebschGordanInclusion_weight_simp (hq : IsGenericQuantumParameter q)
    (j : Fin (min m n + 1)) (l : ℤ) :
    k q • clebschGordanInclusion (m := m) (n := n) (ε := ε) (δ := δ) hq j
        (vec q (m + n - 2 * (j : ℕ)) (ε * δ) l) =
      (((ε * δ : ℤˣ) : ℂ) * q ^ ((m : ℤ) + n - 2 * (j : ℕ) - 2 * l)) •
        clebschGordanInclusion (m := m) (n := n) (ε := ε) (δ := δ) hq j
          (vec q (m + n - 2 * (j : ℕ)) (ε * δ) l) := by
  rw [← map_smul, k_smul_vec, LinearMapClass.map_smul_of_tower, natCast_sub_two_mul_fin]

/-- Every ladder basis vector mapped by `clebschGordanInclusion hq j` lies in the weight space of
eigenvalue `ε * δ * q ^ (m + n - 2j - 2l)`. -/
theorem clebschGordanInclusion_mem_weightSpace (hq : IsGenericQuantumParameter q)
    (j : Fin (min m n + 1)) (l : ℤ) :
    clebschGordanInclusion (m := m) (n := n) (ε := ε) (δ := δ) hq j
        (vec q (m + n - 2 * (j : ℕ)) (ε * δ) l) ∈
      weightSpace q
        (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))
        (((ε * δ : ℤˣ) : ℂ) * q ^ ((m : ℤ) + n - 2 * (j : ℕ) - 2 * l)) := by
  rw [mem_weightSpace_iff]
  exact clebschGordanInclusion_weight_simp hq j l

/-- The inverse Cartan generator `kInv q` acts diagonally on the image of every ladder basis
vector under `clebschGordanInclusion hq j`. -/
theorem clebschGordanInclusion_kInv_vec (hq : IsGenericQuantumParameter q)
    (j : Fin (min m n + 1)) (l : ℤ) :
    kInv q • clebschGordanInclusion (m := m) (n := n) (ε := ε) (δ := δ) hq j
        (vec q (m + n - 2 * (j : ℕ)) (ε * δ) l) =
      (((ε * δ : ℤˣ) : ℂ) * q ^ (2 * l - ((m : ℤ) + n - 2 * (j : ℕ)))) •
        clebschGordanInclusion (m := m) (n := n) (ε := ε) (δ := δ) hq j
          (vec q (m + n - 2 * (j : ℕ)) (ε * δ) l) := by
  rw [← map_smul, kInv_smul_vec, LinearMapClass.map_smul_of_tower, natCast_sub_two_mul_fin]

/-- The generator `k q` acts diagonally on every ladder vector embedded via the left-associated
triple-tensor inclusion `clebschGordanLeftInclusion hq i j`. -/
@[scoped simp]
theorem clebschGordanLeftInclusion_weight_simp (hq : IsGenericQuantumParameter q)
    (i : Fin (min m n + 1)) (j : Fin (min (m + n - 2 * (i : ℕ)) p + 1)) (l : ℤ) :
    k q • clebschGordanLeftInclusion (m := m) (n := n) (p := p) (ε := ε) (δ := δ) (ζ := ζ)
        hq i j (vec q (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)) ((ε * δ) * ζ) l) =
      ((((ε * δ) * ζ : ℤˣ) : ℂ) *
          q ^ ((m : ℤ) + n + p - 2 * (i : ℕ) - 2 * (j : ℕ) - 2 * l)) •
        clebschGordanLeftInclusion (m := m) (n := n) (p := p) (ε := ε) (δ := δ) (ζ := ζ)
          hq i j (vec q (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)) ((ε * δ) * ζ) l) := by
  have hexp :
      ((m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ) : ℕ) : ℤ) - 2 * l =
        (m : ℤ) + n + p - 2 * (i : ℕ) - 2 * (j : ℕ) - 2 * l := by
    have hi : 2 * (i : ℕ) ≤ m + n := by omega
    have hj : 2 * (j : ℕ) ≤ m + n - 2 * (i : ℕ) + p := by omega
    omega
  rw [← map_smul, k_smul_vec, LinearMapClass.map_smul_of_tower, hexp]

/-- The generator `k q` acts diagonally on every ladder vector embedded via the right-associated
triple-tensor inclusion `clebschGordanRightInclusion hq r s`. -/
@[scoped simp]
theorem clebschGordanRightInclusion_weight_simp (hq : IsGenericQuantumParameter q)
    (r : Fin (min n p + 1)) (s : Fin (min m (n + p - 2 * (r : ℕ)) + 1)) (l : ℤ) :
    k q • clebschGordanRightInclusion (m := m) (n := n) (p := p) (ε := ε) (δ := δ) (ζ := ζ)
        hq r s (vec q (m + (n + p - 2 * (r : ℕ)) - 2 * (s : ℕ)) (ε * (δ * ζ)) l) =
      (((ε * (δ * ζ) : ℤˣ) : ℂ) *
          q ^ ((m : ℤ) + n + p - 2 * (r : ℕ) - 2 * (s : ℕ) - 2 * l)) •
        clebschGordanRightInclusion (m := m) (n := n) (p := p) (ε := ε) (δ := δ) (ζ := ζ)
          hq r s (vec q (m + (n + p - 2 * (r : ℕ)) - 2 * (s : ℕ)) (ε * (δ * ζ)) l) := by
  have hexp :
      ((m + (n + p - 2 * (r : ℕ)) - 2 * (s : ℕ) : ℕ) : ℤ) - 2 * l =
        (m : ℤ) + n + p - 2 * (r : ℕ) - 2 * (s : ℕ) - 2 * l := by
    have hr : 2 * (r : ℕ) ≤ n + p := by omega
    have hs : 2 * (s : ℕ) ≤ m + (n + p - 2 * (r : ℕ)) := by omega
    omega
  rw [← map_smul, k_smul_vec, LinearMapClass.map_smul_of_tower, hexp]

end ClebschGordanWeights

/-! ### 2. Recoupling coherence and explicit spin-$1/2$ Clebsch--Gordan vectors -/

section RecouplingAndSpinHalf

variable {q : ℂ} [Fact (q ≠ 0)] {m n p : ℕ} {ε δ ζ : ℤˣ}

/-- Equivalence-level commuting square between `clebschGordanLeftEquiv`, `BialgebraModule.assoc`,
`clebschGordanRecouplingEquiv`, and `clebschGordanRightEquiv`. -/
theorem clebschGordanLeftRight_recouplingEquiv (hq : IsGenericQuantumParameter q) :
    (clebschGordanLeftEquiv (q := q) (m := m) (n := n) (p := p) (ε := ε) (δ := δ) (ζ := ζ)
        hq).trans
      (BialgebraModule.assoc ℂ (UqSl2 q)
        (LadderModule q m ε) (LadderModule q n δ) (LadderModule q p ζ)) =
      (clebschGordanRecouplingEquiv hq).trans (clebschGordanRightEquiv hq) := by
  ext x
  simp

/-- Pointwise evaluation of `clebschGordanLeftRight_recouplingEquiv`. -/
theorem clebschGordanLeftRight_recouplingEquiv_apply (hq : IsGenericQuantumParameter q)
    (x : ClebschGordanLeft q m n p ε δ ζ) :
    BialgebraModule.assoc ℂ (UqSl2 q)
        (LadderModule q m ε) (LadderModule q n δ) (LadderModule q p ζ)
        (clebschGordanLeftEquiv hq x) =
      clebschGordanRightEquiv hq (clebschGordanRecouplingEquiv hq x) := by
  simp

/-- Inverse commuting square relating `clebschGordanRightEquiv`, `(BialgebraModule.assoc).symm`,
`(clebschGordanRecouplingEquiv).symm`, and `clebschGordanLeftEquiv`. -/
theorem clebschGordanLeftRight_recouplingEquiv_symm (hq : IsGenericQuantumParameter q) :
    (clebschGordanRightEquiv (q := q) (m := m) (n := n) (p := p) (ε := ε) (δ := δ) (ζ := ζ)
        hq).trans
      (BialgebraModule.assoc ℂ (UqSl2 q)
        (LadderModule q m ε) (LadderModule q n δ) (LadderModule q p ζ)).symm =
      (clebschGordanRecouplingEquiv hq).symm.trans (clebschGordanLeftEquiv hq) := by
  ext x
  simp

omit [Fact (q ≠ 0)] in
/-- Explicit spin-$1/2$ Clebsch--Gordan coefficient `α₁ = -δ q` for the singlet channel `j = 1`
when `q - q⁻¹ ≠ 0`. -/
theorem clebschGordanCoeff_spinHalf_one (hq : q - q⁻¹ ≠ 0) (δ : ℤˣ) :
    clebschGordanCoeff q 1 1 δ 1 1 = -(δ : ℂ) * q := by
  rw [clebschGordanCoeff_succ, clebschGordanCoeff_zero]
  norm_num [quantumInteger_one hq]

/-- Explicit spin-$1/2$ triplet highest vector `w₀ = v₀ ⊗ v₀` in `L_1^ε ⊗ L_1^δ`. -/
theorem clebschGordanVector_spinHalf_zero (ε δ : ℤˣ) :
    clebschGordanVector q 1 ε 1 δ 0 =
      tmul ℂ (UqSl2 q) (vec q 1 ε 0) (vec q 1 δ 0) :=
  clebschGordanVector_zero 1 ε 1 δ

/-- Explicit spin-$1/2$ singlet highest vector `w₁ = v₀ ⊗ v₁ - (δ q) • (v₁ ⊗ v₀)` in
`L_1^ε ⊗ L_1^δ` when `q - q⁻¹ ≠ 0`. -/
theorem clebschGordanVector_spinHalf_one (hq : q - q⁻¹ ≠ 0) (ε δ : ℤˣ) :
    clebschGordanVector q 1 ε 1 δ 1 =
      tmul ℂ (UqSl2 q) (vec q 1 ε 0) (vec q 1 δ 1) -
        ((δ : ℂ) * q) • tmul ℂ (UqSl2 q) (vec q 1 ε 1) (vec q 1 δ 0) := by
  rw [clebschGordanVector_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, sub_zero, clebschGordanCoeff_zero, one_smul, Nat.cast_one, sub_self,
    clebschGordanCoeff_spinHalf_one hq δ]
  rw [neg_mul, neg_smul, sub_eq_add_neg]

private theorem units_int_cast_sq (δ : ℤˣ) : ((δ : ℂ) ^ 2) = 1 := by
  rcases Int.units_eq_one_or δ with rfl | rfl <;> norm_num

omit [Fact (q ≠ 0)] in
private theorem quantumInteger_two (hq : q - q⁻¹ ≠ 0) :
    quantumInteger q 2 = q + q⁻¹ := by
  have h1 : (2 : ℤ) = ((1 : ℕ) : ℤ) + 1 := by norm_num
  rw [h1, quantumInteger_natCast_succ hq 1, Nat.cast_one, quantumInteger_one hq]
  ring

omit [Fact (q ≠ 0)] in
private theorem quantumFactorial_two (hq : q - q⁻¹ ≠ 0) :
    quantumFactorial q 2 = q + q⁻¹ := by
  rw [quantumFactorial_succ, quantumFactorial_succ, quantumFactorial_zero,
    Nat.cast_zero, zero_add, quantumInteger_one hq, Nat.cast_one]
  norm_num [quantumInteger_two hq]

/-- Explicit image of the middle triplet vector `v₁` under the `j = 0` Clebsch--Gordan inclusion
into `L_1^ε ⊗ L_1^δ`. -/
theorem clebschGordanInclusion_spinHalf_triplet_vec_one (hq : IsGenericQuantumParameter q)
    (ε δ : ℤˣ) :
    clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 0 (vec q 2 (ε * δ) 1) =
      ((δ : ℂ) * q⁻¹) • tmul ℂ (UqSl2 q) (vec q 1 ε 1) (vec q 1 δ 0) +
        tmul ℂ (UqSl2 q) (vec q 1 ε 0) (vec q 1 δ 1) := by
  have hsub : q - q⁻¹ ≠ 0 := hq.sub_inv_ne_zero
  have hfac1 : quantumFactorial q 1 = 1 := by
    rw [quantumFactorial_succ, quantumFactorial_zero, Nat.cast_zero, zero_add,
      quantumInteger_one hsub, one_mul]
  have hvec := clebschGordanInclusion_vec (m := 1) (n := 1) (ε := ε) (δ := δ) hq 0 1
  simp only [Fin.val_zero, Nat.cast_one, pow_one, hfac1, inv_one, one_smul,
    clebschGordanVector_spinHalf_zero] at hvec
  rw [hvec, f_smul_tmul, f_smul_vec, f_smul_vec, kInv_smul_vec]
  norm_num [quantumInteger_one hsub]

/-- Explicit image of the lowest triplet vector `v₂` under the `j = 0` Clebsch--Gordan inclusion
into `L_1^ε ⊗ L_1^δ`. -/
theorem clebschGordanInclusion_spinHalf_triplet_vec_two (hq : IsGenericQuantumParameter q)
    (ε δ : ℤˣ) :
    clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 0 (vec q 2 (ε * δ) 2) =
      (δ : ℂ) • tmul ℂ (UqSl2 q) (vec q 1 ε 1) (vec q 1 δ 1) := by
  have hsub : q - q⁻¹ ≠ 0 := hq.sub_inv_ne_zero
  have hq0 : q ≠ 0 := hq.ne_zero
  have hq2 : q + q⁻¹ ≠ 0 := by
    intro h
    have hsq : q ^ 2 = -1 := by
      have hm := congrArg (q * ·) h
      simp only [mul_add, mul_inv_cancel₀ hq0, mul_zero] at hm
      linear_combination hm
    have h4 : q ^ 4 = 1 := by
      calc
        q ^ 4 = (q ^ 2) ^ 2 := by ring
        _ = (-1 : ℂ) ^ 2 := by rw [hsq]
        _ = 1 := by norm_num
    exact hq.pow_ne_one (by norm_num : 0 < 4) h4
  have hvec := clebschGordanInclusion_vec (m := 1) (n := 1) (ε := ε) (δ := δ) hq 0 2
  simp only [Fin.val_zero, Nat.cast_ofNat, clebschGordanVector_spinHalf_zero,
    quantumFactorial_two hsub] at hvec
  have hf1 : f q • tmul ℂ (UqSl2 q) (vec q 1 ε 0) (vec q 1 δ 0) =
      ((δ : ℂ) * q⁻¹) • tmul ℂ (UqSl2 q) (vec q 1 ε 1) (vec q 1 δ 0) +
        tmul ℂ (UqSl2 q) (vec q 1 ε 0) (vec q 1 δ 1) := by
    rw [f_smul_tmul, f_smul_vec, f_smul_vec, kInv_smul_vec]
    norm_num [quantumInteger_one hsub]
  have hf_v1_ε : f q • vec q 1 ε 1 = 0 := by
    rw [f_smul_vec]
    have hzero : vec q 1 ε ((1 : ℤ) + 1) = 0 := vec_eq_zero_of_lt (by norm_num)
    rw [hzero, smul_zero]
  have hf_v1_δ : f q • vec q 1 δ 1 = 0 := by
    rw [f_smul_vec]
    have hzero : vec q 1 δ ((1 : ℤ) + 1) = 0 := vec_eq_zero_of_lt (by norm_num)
    rw [hzero, smul_zero]
  have hf2 : f q ^ 2 • tmul ℂ (UqSl2 q) (vec q 1 ε 0) (vec q 1 δ 0) =
      ((δ : ℂ) * (q + q⁻¹)) • tmul ℂ (UqSl2 q) (vec q 1 ε 1) (vec q 1 δ 1) := by
    rw [sq, mul_smul, hf1, smul_add, smul_comm (f q), f_smul_tmul, f_smul_tmul,
      hf_v1_ε, hf_v1_δ, zero_tmul, tmul_zero, zero_add, add_zero, f_smul_vec, f_smul_vec,
      kInv_smul_vec]
    norm_num [quantumInteger_one hsub]
    rw [← add_smul]
    congr 1
    ring
  rw [hvec, hf2, smul_smul]
  congr 1
  rw [← mul_assoc, mul_comm (q + q⁻¹)⁻¹, mul_assoc, inv_mul_cancel₀ hq2, mul_one]

end RecouplingAndSpinHalf

/-! ### 3. Rank-one antisymmetric projector `pMinus` and singlet coordinate vectors -/

section PMinusAndSinglet

/-- The $q$-deformed singlet coordinate vector `(0, 1, -q, 0)` on `Fin 2 × Fin 2`. -/
def qSingletVec {R : Type*} [Ring R] (q : R) : Fin 2 × Fin 2 → R :=
  fun p ↦ if p = (0, 1) then 1 else if p = (1, 0) then -q else 0

/-- Unfolding formula for `qSingletVec`. -/
theorem qSingletVec_def {R : Type*} [Ring R] (q : R) :
    qSingletVec q = fun p : Fin 2 × Fin 2 ↦
      if p = (0, 1) then 1 else if p = (1, 0) then -q else 0 := by rfl

/-- Entrywise evaluation of `qSingletVec`. -/
@[simp]
theorem qSingletVec_apply {R : Type*} [Ring R] (q : R) (p : Fin 2 × Fin 2) :
    qSingletVec q p = if p = (0, 1) then 1 else if p = (1, 0) then -q else 0 := by rfl

/-- Classical singlet coordinate vector `(0, 1, -1, 0)` on `Fin 2 × Fin 2`. -/
def singletVec {R : Type*} [Ring R] : Fin 2 × Fin 2 → R :=
  qSingletVec (1 : R)

/-- Unfolding formula for `singletVec`. -/
theorem singletVec_def {R : Type*} [Ring R] :
    (singletVec : Fin 2 × Fin 2 → R) =
      fun p : Fin 2 × Fin 2 ↦ if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0 := by rfl

/-- Entrywise evaluation of `singletVec`. -/
@[simp]
theorem singletVec_apply {R : Type*} [Ring R] (p : Fin 2 × Fin 2) :
    (singletVec : Fin 2 × Fin 2 → R) p =
      if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0 := by rfl

/-- Specialization of `qSingletVec` at `q = 1` recovers `singletVec`. -/
@[simp]
theorem qSingletVec_one {R : Type*} [Ring R] :
    qSingletVec (1 : R) = (singletVec : Fin 2 × Fin 2 → R) := by rfl

section PMinusField

variable {𝕜 : Type*} [Field 𝕜]

/-- Rank-one outer-product factorization `pMinus 𝕜 = 2⁻¹ • vecMulVec singletVec singletVec`
whenever `(2 : 𝕜) ≠ 0`. -/
theorem uqGl2_pMinus_eq_vecMulVec (h2 : (2 : 𝕜) ≠ 0) :
    pMinus 𝕜 = (2 : 𝕜)⁻¹ • Matrix.vecMulVec (singletVec : Fin 2 × Fin 2 → 𝕜) singletVec := by
  rw [← one_smul 𝕜 (pMinus 𝕜), ← inv_mul_cancel₀ h2, mul_smul]
  congr 1
  ext p r
  fin_cases p <;> fin_cases r <;> simp [Matrix.vecMulVec_apply, mul_inv_cancel₀ h2]

/-- `singletVec` is a fixed eigenvector of `pMinus 𝕜` whenever `(2 : 𝕜) ≠ 0`. -/
theorem uqGl2_pMinus_mulVec_singlet (h2 : (2 : 𝕜) ≠ 0) :
    pMinus 𝕜 *ᵥ (singletVec : Fin 2 × Fin 2 → 𝕜) = singletVec := by
  ext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases p <;> simp <;> field_simp [h2] <;> ring

/-- `pMinus 𝕜` is invariant under the tensor-leg swap involution `swapLeg`. -/
@[simp]
theorem uqGl2_pMinus_swapLeg : swapLeg (pMinus 𝕜) = pMinus 𝕜 := by
  ext p r
  fin_cases p <;> fin_cases r <;> simp

/-- `pMinus 𝕜` is symmetric under matrix transposition. -/
@[simp]
theorem uqGl2_pMinus_transpose : (pMinus 𝕜)ᵀ = pMinus 𝕜 := by
  ext p r
  fin_cases p <;> fin_cases r <;> simp

/-- Identification of `pMinus 𝕜` with the `q = 1` Temperley--Lieb / Hecke generator `heckeU 1`
whenever `(2 : 𝕜) ≠ 0`. -/
theorem uqGl2_pMinus_eq_heckeU_one (h2 : (2 : 𝕜) ≠ 0) :
    pMinus 𝕜 = -(2 : 𝕜)⁻¹ • heckeU (1 : 𝕜) := by
  rw [← one_smul 𝕜 (pMinus 𝕜), ← inv_mul_cancel₀ h2, mul_smul, neg_smul, ← smul_neg]
  congr 1
  ext p r
  fin_cases p <;> fin_cases r <;> simp [mul_inv_cancel₀ h2, inv_mul_cancel₀ h2]

/-- The column space of `pMinus 𝕜` is the line spanned by `singletVec` when `(2 : 𝕜) ≠ 0`. -/
theorem uqGl2_pMinus_range_eq_span (h2 : (2 : 𝕜) ≠ 0) :
    LinearMap.range (pMinus 𝕜).mulVecLin =
      Submodule.span 𝕜 {(singletVec : Fin 2 × Fin 2 → 𝕜)} := by
  apply le_antisymm
  · rintro y ⟨v, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨(2 : 𝕜)⁻¹ * dotProduct (singletVec : Fin 2 × Fin 2 → 𝕜) v, ?_⟩
    ext p
    rw [Matrix.mulVecLin_apply, uqGl2_pMinus_eq_vecMulVec h2, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec]
    simp [mul_comm]
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨singletVec, by rw [Matrix.mulVecLin_apply, uqGl2_pMinus_mulVec_singlet h2]⟩

/-- Summary rank-one idempotent projector theorem for `pMinus 𝕜` when `(2 : 𝕜) ≠ 0`:
idempotence, unit trace `tr12 (pMinus 𝕜) = 1`, and matrix rank `1`. -/
theorem uqGl2_pMinus_idempotent_rankOne (h2 : (2 : 𝕜) ≠ 0) :
    pMinus 𝕜 * pMinus 𝕜 = pMinus 𝕜 ∧
    tr12 (pMinus 𝕜) = 1 ∧
    (pMinus 𝕜).rank = 1 := by
  refine ⟨pMinus_mul_self 𝕜 h2, ?_, ?_⟩
  · simp only [tr12_def, Fintype.sum_prod_type, Fin.sum_univ_two, pMinus_apply]
    simp only [↓reduceIte, Prod.swap_prod_mk, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self,
      sub_self, mul_zero, sub_zero, mul_one, zero_add, add_zero]
    field_simp [h2]
    ring
  · have hne : (singletVec : Fin 2 × Fin 2 → 𝕜) ≠ 0 := by
      intro h
      have h01 := congrFun h (0, 1)
      simp at h01
    rw [Matrix.rank, uqGl2_pMinus_range_eq_span h2, finrank_span_singleton hne]

end PMinusField

end PMinusAndSinglet

/-! ### 4. Leg-embedding, trace, transpose, and three-leg compatibility -/

section LegTraceCompat

/-- Trace of the first-leg embedding `leg1 K` equals `2 • K.trace`. -/
@[simp]
theorem tr12_leg1 {A : Type*} [AddCommMonoid A] (K : Matrix (Fin 2) (Fin 2) A) :
    tr12 (leg1 K) = 2 • K.trace := by
  simp only [tr12_def, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    leg1_apply, ↓reduceIte, two_smul]
  abel

/-- Trace of the second-leg embedding `leg2 K` equals `2 • K.trace`. -/
@[simp]
theorem tr12_leg2 {A : Type*} [AddCommMonoid A] (K : Matrix (Fin 2) (Fin 2) A) :
    tr12 (leg2 K) = 2 • K.trace := by
  simp only [tr12_def, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    leg2_apply, ↓reduceIte, two_smul]

/-- Total trace `tr12` is invariant under the tensor-factor swap `swapLeg`. -/
@[simp]
theorem tr12_swapLeg {A : Type*} [AddCommMonoid A]
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) :
    tr12 (swapLeg M) = tr12 M := by
  simp only [tr12_def, swapLeg_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Prod.swap_prod_mk]
  abel

/-- Matrix transposition commutes with `leg1`. -/
@[simp]
theorem leg1_transpose {A : Type*} [Zero A] (K : Matrix (Fin 2) (Fin 2) A) :
    (leg1 K)ᵀ = leg1 Kᵀ := by
  ext p q
  by_cases h : p.2 = q.2
  · simp [Matrix.transpose_apply, h]
  · have h' : q.2 ≠ p.2 := fun hqp ↦ h hqp.symm
    simp [Matrix.transpose_apply, h, h']

/-- Matrix transposition commutes with `leg2`. -/
@[simp]
theorem leg2_transpose {A : Type*} [Zero A] (K : Matrix (Fin 2) (Fin 2) A) :
    (leg2 K)ᵀ = leg2 Kᵀ := by
  ext p q
  by_cases h : p.1 = q.1
  · simp [Matrix.transpose_apply, h]
  · have h' : q.1 ≠ p.1 := fun hqp ↦ h hqp.symm
    simp [Matrix.transpose_apply, h, h']

/-- Embedding `leg1 K` into legs `(1, 2)` coincides with embedding `leg1 K` into legs `(1, 3)`. -/
@[simp]
theorem embed12_leg1 {A : Type*} [Zero A] (K : Matrix (Fin 2) (Fin 2) A) :
    (embed12 (ι := Fin 2) (leg1 K)) = embed13Pair (leg1 K) := by
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
  by_cases h2 : i₂ = j₂ <;> by_cases h3 : i₃ = j₃ <;> simp [h2, h3]

/-- Embedding `leg2 K` into legs `(1, 2)` coincides with embedding `leg1 K` into legs `(2, 3)`. -/
@[simp]
theorem embed12_leg2 {A : Type*} [Zero A] (K : Matrix (Fin 2) (Fin 2) A) :
    (embed12 (ι := Fin 2) (leg2 K)) = embed23Pair (leg1 K) := by
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
  by_cases h1 : i₁ = j₁ <;> by_cases h3 : i₃ = j₃ <;> simp [h1, h3]

/-- Embedding `leg1 K` into legs `(2, 3)` coincides with embedding `leg2 K` into legs `(1, 2)`. -/
theorem embed23Pair_leg1 {A : Type*} [Zero A] (K : Matrix (Fin 2) (Fin 2) A) :
    embed23Pair (leg1 K) = embed12 (ι := Fin 2) (leg2 K) :=
  (embed12_leg2 K).symm

/-- Embedding `leg2 K` into legs `(2, 3)` coincides with embedding `leg2 K` into legs `(1, 3)`. -/
@[simp]
theorem embed23Pair_leg2 {A : Type*} [Zero A] (K : Matrix (Fin 2) (Fin 2) A) :
    embed23Pair (leg2 K) = embed13Pair (leg2 K) := by
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]

/-- Two-leg trace compatibility over any (possibly noncommutative) ring `A`:
`tr12 (leg1 K * leg2 L) = K.trace * L.trace`,
`tr12 (permMatrix * leg1 K * leg2 L) = (K * L).trace`, and
`tr12 ((1 - permMatrix) * (leg1 K * leg2 L)) = K.trace * L.trace - (K * L).trace`. -/
theorem uqGl2_leg1_leg2_tr12_compat {A : Type*} [Ring A] (K L : Matrix (Fin 2) (Fin 2) A) :
    tr12 (leg1 K * leg2 L) = K.trace * L.trace ∧
    tr12 (permMatrix * leg1 K * leg2 L) = (K * L).trace ∧
    tr12 ((1 - permMatrix) * (leg1 K * leg2 L)) = K.trace * L.trace - (K * L).trace := by
  have h1 : tr12 (leg1 K * leg2 L) = K.trace * L.trace := by
    simp only [tr12_def, leg1_mul_leg2_apply, Matrix.trace, Matrix.diag_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, mul_add, add_mul]
    abel
  have h2 : tr12 (permMatrix * leg1 K * leg2 L) = (K * L).trace := by
    rw [Matrix.mul_assoc]
    simp only [tr12_def, permMatrix_mul_apply, leg1_mul_leg2_apply]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Prod.swap_prod_mk, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply]
    abel
  have h3 : tr12 ((1 - permMatrix) * (leg1 K * leg2 L)) = K.trace * L.trace - (K * L).trace := by
    rw [tr12_one_sub_permMatrix_mul]
    simp only [leg1_mul_leg2_apply]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, mul_add,
      add_mul]
    abel
  exact ⟨h1, h2, h3⟩

/-- Explicit scalar-algebra antisymmetric trace identity
`2 * tr12 (pMinus 𝕜 * (leg1 K * leg2 L)) = K.trace * L.trace - (K * L).trace` over any
`𝕜`-algebra `A` when `(2 : 𝕜) ≠ 0`. -/
theorem uqGl2_two_mul_tr12_pMinus_mul_leg1_leg2 {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    (h2 : (2 : 𝕜) ≠ 0) (K L : Matrix (Fin 2) (Fin 2) A) :
    (2 : A) * tr12 ((algebraMap 𝕜 A).mapMatrix (pMinus 𝕜) * (leg1 K * leg2 L)) =
      K.trace * L.trace - (K * L).trace := by
  rw [two_mul_tr12_pMinus_mul h2 (leg1 K * leg2 L), ← tr12_one_sub_permMatrix_mul]
  exact (uqGl2_leg1_leg2_tr12_compat K L).2.2

end LegTraceCompat

/-! ### 5. Kronecker algebra homomorphism and Koszul matrix commutation -/

section KroneckerAndKoszul

section KroneckerDef

variable {𝕜 A B : Type*} [CommSemiring 𝕜] [Semiring A] [Algebra 𝕜 A] [Semiring B] [Algebra 𝕜 B]

private def leg1TensorLeftAlgHom :
    Matrix (Fin 2) (Fin 2) A →ₐ[𝕜] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (A ⊗[𝕜] B) where
  toFun K := leg1 (tensorLeft K : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B))
  map_one' := by simp
  map_mul' K L := by rw [tensorLeft_mul, leg1_mul]
  map_zero' := by
    have h0 : (tensorLeft (0 : Matrix (Fin 2) (Fin 2) A) : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) =
        0 := by
      ext i j; simp
    rw [h0, leg1_zero]
  map_add' K L := by rw [tensorLeft_add, leg1_add]
  commutes' r := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.algebraMap_matrix_apply, leg1_apply, tensorLeft_apply,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]
    by_cases h2 : i₂ = j₂ <;> by_cases h1 : i₁ = j₁
    · subst h1; subst h2
      simp only [↓reduceIte, TensorProduct.smul_tmul', Algebra.TensorProduct.one_def]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]

private def leg2TensorRightAlgHom :
    Matrix (Fin 2) (Fin 2) B →ₐ[𝕜] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (A ⊗[𝕜] B) where
  toFun L := leg2 (tensorRight L : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B))
  map_one' := by simp
  map_mul' K L := by rw [tensorRight_mul, leg2_mul]
  map_zero' := by
    have h0 : (tensorRight (0 : Matrix (Fin 2) (Fin 2) B) : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) =
        0 := by
      ext i j; simp
    rw [h0, leg2_zero]
  map_add' K L := by rw [tensorRight_add, leg2_add]
  commutes' r := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.algebraMap_matrix_apply, leg2_apply, tensorRight_apply,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂
    · subst h1; subst h2
      simp only [↓reduceIte, TensorProduct.tmul_smul, Algebra.TensorProduct.one_def]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]

/-- Kronecker product `𝕜`-algebra homomorphism `M₂(A) ⊗[𝕜] M₂(B) →ₐ[𝕜] M_{2×2}(A ⊗[𝕜] B)`
sending `K ⊗ₜ L ↦ leg1 (tensorLeft K) * leg2 (tensorRight L)`. -/
noncomputable def kroneckerAlgHom :
    Matrix (Fin 2) (Fin 2) A ⊗[𝕜] Matrix (Fin 2) (Fin 2) B →ₐ[𝕜]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (A ⊗[𝕜] B) :=
  Algebra.TensorProduct.lift (leg1TensorLeftAlgHom (𝕜 := 𝕜) (A := A) (B := B))
    (leg2TensorRightAlgHom (𝕜 := 𝕜) (A := A) (B := B))
    fun K L ↦ leg1_tensorLeft_comm_leg2_tensorRight (𝕜 := 𝕜) K L

/-- Evaluation of `kroneckerAlgHom` on a pure tensor `K ⊗ₜ[𝕜] L`. -/
@[simp]
theorem kroneckerAlgHom_tmul (K : Matrix (Fin 2) (Fin 2) A) (L : Matrix (Fin 2) (Fin 2) B) :
    kroneckerAlgHom (K ⊗ₜ[𝕜] L) =
      leg1 (tensorLeft K : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) *
        leg2 (tensorRight L : Matrix (Fin 2) (Fin 2) (A ⊗[𝕜] B)) := by
  simp [kroneckerAlgHom, leg1TensorLeftAlgHom, leg2TensorRightAlgHom]

/-- Entrywise formula for `kroneckerAlgHom (K ⊗ₜ[𝕜] L)`. -/
@[simp]
theorem kroneckerAlgHom_tmul_apply (K : Matrix (Fin 2) (Fin 2) A) (L : Matrix (Fin 2) (Fin 2) B)
    (p q : Fin 2 × Fin 2) :
    kroneckerAlgHom (K ⊗ₜ[𝕜] L) p q = K p.1 q.1 ⊗ₜ[𝕜] L p.2 q.2 := by
  rw [kroneckerAlgHom_tmul, leg1_mul_leg2_apply, tensorLeft_apply, tensorRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The total trace `tr12` sends `kroneckerAlgHom (K ⊗ₜ L)` to `K.trace ⊗ₜ L.trace`. -/
theorem tr12_kroneckerAlgHom_tmul (K : Matrix (Fin 2) (Fin 2) A) (L : Matrix (Fin 2) (Fin 2) B) :
    tr12 (kroneckerAlgHom (K ⊗ₜ[𝕜] L)) = K.trace ⊗ₜ[𝕜] L.trace := by
  simp only [tr12_def, kroneckerAlgHom_tmul_apply, Matrix.trace, Matrix.diag_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

end KroneckerDef

/-- The quarter-turn Koszul matrix `J₁ = [[0, 1], [-1, 0]]` satisfies `J₁ ^ 2 = -1`. -/
theorem koszulMatrixLeft_mul_self :
    Algebra.TensorProduct.koszulMatrixLeft * Algebra.TensorProduct.koszulMatrixLeft = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The reflection Koszul matrix `J₂ = [[1, 0], [0, -1]]` satisfies `J₂ ^ 2 = 1`. -/
theorem koszulMatrixRight_mul_self :
    Algebra.TensorProduct.koszulMatrixRight * Algebra.TensorProduct.koszulMatrixRight = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Bridge between Koszul double-anticommutation in `M₂(ℤ) ⊗[ℤ] M₂(ℤ)` and two-leg tensor matrix
calculus: `leg1 J₁ * leg2 J₁` commutes with `leg1 J₂ * leg2 J₂` (with nonzero product), while the
single-leg embeddings `leg1 J₁` and `leg1 J₂` do not commute, and `kroneckerAlgHom` preserves the
Koszul commutation relation. -/
theorem koszulMatrixLeftRight_tensor_comm :
    Commute
      (leg1 Algebra.TensorProduct.koszulMatrixLeft *
        leg2 Algebra.TensorProduct.koszulMatrixLeft)
      (leg1 Algebra.TensorProduct.koszulMatrixRight *
        leg2 Algebra.TensorProduct.koszulMatrixRight) ∧
    Commute
      (kroneckerAlgHom (𝕜 := ℤ)
        (Algebra.TensorProduct.koszulMatrixLeft ⊗ₜ[ℤ]
          Algebra.TensorProduct.koszulMatrixLeft))
      (kroneckerAlgHom (𝕜 := ℤ)
        (Algebra.TensorProduct.koszulMatrixRight ⊗ₜ[ℤ]
          Algebra.TensorProduct.koszulMatrixRight)) ∧
    ¬ Commute
      (leg1 Algebra.TensorProduct.koszulMatrixLeft)
      (leg1 Algebra.TensorProduct.koszulMatrixRight) ∧
    (leg1 Algebra.TensorProduct.koszulMatrixLeft *
        leg2 Algebra.TensorProduct.koszulMatrixLeft) *
      (leg1 Algebra.TensorProduct.koszulMatrixRight *
        leg2 Algebra.TensorProduct.koszulMatrixRight) ≠ 0 := by
  have hcomm_kron :
      Commute
        (kroneckerAlgHom (𝕜 := ℤ)
          (Algebra.TensorProduct.koszulMatrixLeft ⊗ₜ[ℤ]
            Algebra.TensorProduct.koszulMatrixLeft))
        (kroneckerAlgHom (𝕜 := ℤ)
          (Algebra.TensorProduct.koszulMatrixRight ⊗ₜ[ℤ]
            Algebra.TensorProduct.koszulMatrixRight)) :=
    Algebra.TensorProduct.commute_koszulMatrixLeft_tmul_koszulMatrixRight_tmul.map
      (kroneckerAlgHom (𝕜 := ℤ) (A := ℤ) (B := ℤ))
  have hcomm_leg :
      Commute
        (leg1 Algebra.TensorProduct.koszulMatrixLeft *
          leg2 Algebra.TensorProduct.koszulMatrixLeft)
        (leg1 Algebra.TensorProduct.koszulMatrixRight *
          leg2 Algebra.TensorProduct.koszulMatrixRight) := by
    rw [commute_iff_eq]
    have hmul : ∀ X₁ X₂ Y₁ Y₂ : Matrix (Fin 2) (Fin 2) ℤ,
        (leg1 X₁ * leg2 X₂) * (leg1 Y₁ * leg2 Y₂) = leg1 (X₁ * Y₁) * leg2 (X₂ * Y₂) := by
      intro X₁ X₂ Y₁ Y₂
      calc
        (leg1 X₁ * leg2 X₂) * (leg1 Y₁ * leg2 Y₂)
            = leg1 X₁ * ((leg2 X₂ * leg1 Y₁) * leg2 Y₂) := by
                simp only [Matrix.mul_assoc]
        _ = leg1 X₁ * ((leg1 Y₁ * leg2 X₂) * leg2 Y₂) := by
                rw [← leg1_mul_leg2_eq_leg2_mul_leg1 Y₁ X₂ (fun _ _ _ _ ↦ mul_comm _ _)]
        _ = (leg1 X₁ * leg1 Y₁) * (leg2 X₂ * leg2 Y₂) := by
                simp only [Matrix.mul_assoc]
        _ = leg1 (X₁ * Y₁) * leg2 (X₂ * Y₂) := by
                rw [← leg1_mul, ← leg2_mul]
    rw [hmul, hmul]
    ext p q
    rw [leg1_mul_leg2_apply, leg1_mul_leg2_apply]
    have hanti := Algebra.TensorProduct.koszulMatrixLeft_mul_koszulMatrixRight_add_comm
    have hswap : Algebra.TensorProduct.koszulMatrixLeft *
        Algebra.TensorProduct.koszulMatrixRight =
        -(Algebra.TensorProduct.koszulMatrixRight *
          Algebra.TensorProduct.koszulMatrixLeft) :=
      eq_neg_of_add_eq_zero_left hanti
    rw [hswap]
    simp only [Matrix.neg_apply, neg_mul_neg]
  have hnot_leg1 :
      ¬ Commute
        (leg1 Algebra.TensorProduct.koszulMatrixLeft)
        (leg1 Algebra.TensorProduct.koszulMatrixRight) := by
    intro h
    have h01 : ((leg1 Algebra.TensorProduct.koszulMatrixLeft *
        leg1 Algebra.TensorProduct.koszulMatrixRight) (0, 0) (1, 0)) =
      ((leg1 Algebra.TensorProduct.koszulMatrixRight *
        leg1 Algebra.TensorProduct.koszulMatrixLeft) (0, 0) (1, 0)) := by
      rw [h.eq]
    rw [← leg1_mul, ← leg1_mul] at h01
    revert h01
    simp [Matrix.mul_apply]
  have hne_zero :
      (leg1 Algebra.TensorProduct.koszulMatrixLeft *
          leg2 Algebra.TensorProduct.koszulMatrixLeft) *
        (leg1 Algebra.TensorProduct.koszulMatrixRight *
          leg2 Algebra.TensorProduct.koszulMatrixRight) ≠ 0 := by
    intro h
    have hprod :
        (leg1 Algebra.TensorProduct.koszulMatrixLeft *
            leg2 Algebra.TensorProduct.koszulMatrixLeft) *
          (leg1 Algebra.TensorProduct.koszulMatrixRight *
            leg2 Algebra.TensorProduct.koszulMatrixRight) =
          leg1 (Algebra.TensorProduct.koszulMatrixLeft *
              Algebra.TensorProduct.koszulMatrixRight) *
            leg2 (Algebra.TensorProduct.koszulMatrixLeft *
              Algebra.TensorProduct.koszulMatrixRight) := by
      calc
        _ = leg1 Algebra.TensorProduct.koszulMatrixLeft *
              ((leg2 Algebra.TensorProduct.koszulMatrixLeft *
                leg1 Algebra.TensorProduct.koszulMatrixRight) *
                leg2 Algebra.TensorProduct.koszulMatrixRight) := by
              simp only [Matrix.mul_assoc]
        _ = leg1 Algebra.TensorProduct.koszulMatrixLeft *
              ((leg1 Algebra.TensorProduct.koszulMatrixRight *
                leg2 Algebra.TensorProduct.koszulMatrixLeft) *
                leg2 Algebra.TensorProduct.koszulMatrixRight) := by
              rw [← leg1_mul_leg2_eq_leg2_mul_leg1 Algebra.TensorProduct.koszulMatrixRight
                Algebra.TensorProduct.koszulMatrixLeft (fun _ _ _ _ ↦ mul_comm _ _)]
        _ = (leg1 Algebra.TensorProduct.koszulMatrixLeft *
              leg1 Algebra.TensorProduct.koszulMatrixRight) *
              (leg2 Algebra.TensorProduct.koszulMatrixLeft *
                leg2 Algebra.TensorProduct.koszulMatrixRight) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [← leg1_mul, ← leg2_mul]
    rw [hprod] at h
    have h01 := congrFun (congrFun h (0, 0)) (1, 1)
    rw [leg1_mul_leg2_apply] at h01
    revert h01
    simp [Matrix.mul_apply]
  exact ⟨hcomm_leg, hcomm_kron, hnot_leg1, hne_zero⟩

/-- Associator compatibility of Koszul double-anticommutation across all three tensor-factor pairs
`(1, 2)`, `(1, 3)`, and `(2, 3)` under `Algebra.TensorProduct.assoc`. -/
theorem koszulMatrixLeftRight_tensor_assoc :
    Commute
      (Algebra.TensorProduct.assoc ℤ ℤ ℤ (Matrix (Fin 2) (Fin 2) ℤ)
        (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ)
        ((Algebra.TensorProduct.koszulMatrixLeft ⊗ₜ[ℤ]
          Algebra.TensorProduct.koszulMatrixLeft) ⊗ₜ[ℤ] (1 : Matrix (Fin 2) (Fin 2) ℤ)))
      (Algebra.TensorProduct.assoc ℤ ℤ ℤ (Matrix (Fin 2) (Fin 2) ℤ)
        (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ)
        ((Algebra.TensorProduct.koszulMatrixRight ⊗ₜ[ℤ]
          Algebra.TensorProduct.koszulMatrixRight) ⊗ₜ[ℤ] (1 : Matrix (Fin 2) (Fin 2) ℤ))) ∧
    Commute
      (Algebra.TensorProduct.assoc ℤ ℤ ℤ (Matrix (Fin 2) (Fin 2) ℤ)
        (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ)
        ((Algebra.TensorProduct.koszulMatrixLeft ⊗ₜ[ℤ]
          (1 : Matrix (Fin 2) (Fin 2) ℤ)) ⊗ₜ[ℤ] Algebra.TensorProduct.koszulMatrixLeft))
      (Algebra.TensorProduct.assoc ℤ ℤ ℤ (Matrix (Fin 2) (Fin 2) ℤ)
        (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ)
        ((Algebra.TensorProduct.koszulMatrixRight ⊗ₜ[ℤ]
          (1 : Matrix (Fin 2) (Fin 2) ℤ)) ⊗ₜ[ℤ] Algebra.TensorProduct.koszulMatrixRight)) ∧
    Commute
      (Algebra.TensorProduct.assoc ℤ ℤ ℤ (Matrix (Fin 2) (Fin 2) ℤ)
        (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ)
        (((1 : Matrix (Fin 2) (Fin 2) ℤ) ⊗ₜ[ℤ]
          Algebra.TensorProduct.koszulMatrixLeft) ⊗ₜ[ℤ] Algebra.TensorProduct.koszulMatrixLeft))
      (Algebra.TensorProduct.assoc ℤ ℤ ℤ (Matrix (Fin 2) (Fin 2) ℤ)
        (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ)
        (((1 : Matrix (Fin 2) (Fin 2) ℤ) ⊗ₜ[ℤ]
          Algebra.TensorProduct.koszulMatrixRight) ⊗ₜ[ℤ]
          Algebra.TensorProduct.koszulMatrixRight)) := by
  let α := Algebra.TensorProduct.assoc ℤ ℤ ℤ (Matrix (Fin 2) (Fin 2) ℤ)
    (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ)
  have hanti := Algebra.TensorProduct.koszulMatrixLeft_mul_koszulMatrixRight_add_comm
  have h12 : Commute
      ((Algebra.TensorProduct.koszulMatrixLeft ⊗ₜ[ℤ]
          Algebra.TensorProduct.koszulMatrixLeft) ⊗ₜ[ℤ] (1 : Matrix (Fin 2) (Fin 2) ℤ))
      ((Algebra.TensorProduct.koszulMatrixRight ⊗ₜ[ℤ]
          Algebra.TensorProduct.koszulMatrixRight) ⊗ₜ[ℤ] (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
    rw [commute_iff_eq, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.commute_koszulMatrixLeft_tmul_koszulMatrixRight_tmul.eq,
      ← Algebra.TensorProduct.tmul_mul_tmul]
  have h13 : Commute
      ((Algebra.TensorProduct.koszulMatrixLeft ⊗ₜ[ℤ]
          (1 : Matrix (Fin 2) (Fin 2) ℤ)) ⊗ₜ[ℤ] Algebra.TensorProduct.koszulMatrixLeft)
      ((Algebra.TensorProduct.koszulMatrixRight ⊗ₜ[ℤ]
          (1 : Matrix (Fin 2) (Fin 2) ℤ)) ⊗ₜ[ℤ] Algebra.TensorProduct.koszulMatrixRight) := by
    refine Algebra.TensorProduct.commute_tmul_of_anticommute ?_ hanti
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      ← TensorProduct.add_tmul, hanti, TensorProduct.zero_tmul]
  have h23 : Commute
      (((1 : Matrix (Fin 2) (Fin 2) ℤ) ⊗ₜ[ℤ]
          Algebra.TensorProduct.koszulMatrixLeft) ⊗ₜ[ℤ] Algebra.TensorProduct.koszulMatrixLeft)
      (((1 : Matrix (Fin 2) (Fin 2) ℤ) ⊗ₜ[ℤ]
          Algebra.TensorProduct.koszulMatrixRight) ⊗ₜ[ℤ]
          Algebra.TensorProduct.koszulMatrixRight) := by
    refine Algebra.TensorProduct.commute_tmul_of_anticommute ?_ hanti
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      ← TensorProduct.tmul_add, hanti, TensorProduct.tmul_zero]
  exact ⟨h12.map α, h13.map α, h23.map α⟩

/-- Three-leg matrix embeddings `embed12`, `embed13Pair`, and `embed23Pair` preserve the Koszul
double-anticommutation commutation law across all three leg pairs. -/
theorem koszulMatrixLeftRight_threeLeg_comm :
    Commute
      (embed12 (ι := Fin 2)
        (leg1 Algebra.TensorProduct.koszulMatrixLeft *
          leg2 Algebra.TensorProduct.koszulMatrixLeft))
      (embed12 (ι := Fin 2)
        (leg1 Algebra.TensorProduct.koszulMatrixRight *
          leg2 Algebra.TensorProduct.koszulMatrixRight)) ∧
    Commute
      (embed13Pair
        (leg1 Algebra.TensorProduct.koszulMatrixLeft *
          leg2 Algebra.TensorProduct.koszulMatrixLeft))
      (embed13Pair
        (leg1 Algebra.TensorProduct.koszulMatrixRight *
          leg2 Algebra.TensorProduct.koszulMatrixRight)) ∧
    Commute
      (embed23Pair
        (leg1 Algebra.TensorProduct.koszulMatrixLeft *
          leg2 Algebra.TensorProduct.koszulMatrixLeft))
      (embed23Pair
        (leg1 Algebra.TensorProduct.koszulMatrixRight *
          leg2 Algebra.TensorProduct.koszulMatrixRight)) := by
  have h := koszulMatrixLeftRight_tensor_comm.1.eq
  refine ⟨?_, ?_, ?_⟩
  · rw [commute_iff_eq, ← embed12_mul, ← embed12_mul, h]
  · rw [commute_iff_eq, ← embed13Pair_mul, ← embed13Pair_mul, h]
  · rw [commute_iff_eq, ← embed23Pair_mul, ← embed23Pair_mul, h]

end KroneckerAndKoszul

/-! ### 6. Quantum antisymmetrizer and exact spin-$1/2$ singlet projector bridge -/

section QuantumAntisymmetrizer

variable {𝕜 : Type*} [Field 𝕜]

/-- The $q$-deformed antisymmetrizer $P^-(q) = -(q + q^{-1})^{-1} U(q^{-1})$ on
$\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$. -/
def qAntisymmetrizer (q : 𝕜) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  -(q + q⁻¹)⁻¹ • heckeU q⁻¹

/-- Unfolding formula for `qAntisymmetrizer`. -/
theorem qAntisymmetrizer_def (q : 𝕜) :
    qAntisymmetrizer q = -(q + q⁻¹)⁻¹ • heckeU q⁻¹ := by
  rw [qAntisymmetrizer]

/-- Entrywise evaluation of `qAntisymmetrizer`. -/
@[simp]
theorem qAntisymmetrizer_apply (q : 𝕜) (p r : Fin 2 × Fin 2) :
    qAntisymmetrizer q p r = -(q + q⁻¹)⁻¹ * heckeU q⁻¹ p r := by
  rw [qAntisymmetrizer_def]
  rfl

/-- At `q = 1`, `qAntisymmetrizer 1` coincides identically with `pMinus 𝕜`. -/
@[simp]
theorem qAntisymmetrizer_one : qAntisymmetrizer (1 : 𝕜) = pMinus 𝕜 := by
  ext p r
  fin_cases p <;> fin_cases r <;> simp [qAntisymmetrizer_apply, one_add_one_eq_two]

/-- Rank-one outer-product factorization of `qAntisymmetrizer q` in terms of `qSingletVec q`
whenever `q ≠ 0` and `q + q⁻¹ ≠ 0`. -/
theorem qAntisymmetrizer_eq_vecMulVec {q : 𝕜} (hq : q ≠ 0) (hq2 : q + q⁻¹ ≠ 0) :
    qAntisymmetrizer q =
      (q * (q + q⁻¹))⁻¹ • Matrix.vecMulVec (qSingletVec q) (qSingletVec q) := by
  have hqsq : q ^ 2 + 1 ≠ 0 := by
    intro h
    apply hq2
    have h1 : q * (q + q⁻¹) = q ^ 2 + 1 := by rw [mul_add, mul_inv_cancel₀ hq, sq]
    exact (mul_eq_zero.mp (h1.trans h)).resolve_left hq
  rw [← one_smul 𝕜 (qAntisymmetrizer q), ← inv_mul_cancel₀ (mul_ne_zero hq hq2), mul_smul]
  congr 1
  ext p r
  fin_cases p <;> fin_cases r <;> simp [Matrix.vecMulVec_apply] <;> field_simp [hq, hq2, hqsq]

/-- `qAntisymmetrizer q` is symmetric under matrix transposition. -/
@[simp]
theorem qAntisymmetrizer_transpose (q : 𝕜) : (qAntisymmetrizer q)ᵀ = qAntisymmetrizer q := by
  ext p r
  fin_cases p <;> fin_cases r <;> simp

/-- Idempotence `qAntisymmetrizer q * qAntisymmetrizer q = qAntisymmetrizer q` whenever
`q ≠ 0` and `q + q⁻¹ ≠ 0`. -/
theorem qAntisymmetrizer_mul_self {q : 𝕜} (hq : q ≠ 0) (hq2 : q + q⁻¹ ≠ 0) :
    qAntisymmetrizer q * qAntisymmetrizer q = qAntisymmetrizer q := by
  rw [qAntisymmetrizer_def, Matrix.smul_mul, Matrix.mul_smul, heckeU_sq q⁻¹ (inv_ne_zero hq),
    inv_inv, smul_smul, smul_smul]
  congr 1
  calc
    -(q + q⁻¹)⁻¹ * -(q + q⁻¹)⁻¹ * -(q⁻¹ + q)
        = -(q + q⁻¹)⁻¹ * ((q + q⁻¹)⁻¹ * (q + q⁻¹)) := by ring
    _ = -(q + q⁻¹)⁻¹ := by rw [inv_mul_cancel₀ hq2, mul_one]

/-- Total trace `tr12 (qAntisymmetrizer q) = 1` whenever `q + q⁻¹ ≠ 0`. -/
theorem tr12_qAntisymmetrizer {q : 𝕜} (hq2 : q + q⁻¹ ≠ 0) :
    tr12 (qAntisymmetrizer q) = 1 := by
  simp only [tr12_def, Fintype.sum_prod_type, Fin.sum_univ_two, qAntisymmetrizer_apply,
    heckeU_apply, rMatrix_apply, Matrix.one_apply, Prod.swap_prod_mk]
  simp only [↓reduceIte, sub_self, mul_zero, zero_add, add_zero, Prod.mk.injEq, zero_ne_one,
    one_ne_zero, and_self, mul_one, zero_sub, inv_inv, sub_sub_cancel_left]
  calc
    -(q + q⁻¹)⁻¹ * -q⁻¹ + -(q + q⁻¹)⁻¹ * -q
        = (q + q⁻¹)⁻¹ * (q + q⁻¹) := by ring
    _ = 1 := inv_mul_cancel₀ hq2

/-- `qSingletVec q` is a fixed eigenvector of `qAntisymmetrizer q` whenever `q ≠ 0` and
`q + q⁻¹ ≠ 0`. -/
theorem qAntisymmetrizer_mulVec_qSingletVec {q : 𝕜} (hq : q ≠ 0) (hq2 : q + q⁻¹ ≠ 0) :
    qAntisymmetrizer q *ᵥ qSingletVec q = qSingletVec q := by
  rw [qAntisymmetrizer_eq_vecMulVec hq hq2, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  have hdot : dotProduct (qSingletVec q) (qSingletVec q) = q * (q + q⁻¹) := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, qSingletVec_apply]
    simp only [Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte,
      mul_zero, zero_add, add_zero, mul_one, neg_mul_neg]
    rw [mul_add, mul_inv_cancel₀ hq]
    ring
  ext p
  simp only [Pi.smul_apply, smul_eq_mul, op_smul_eq_smul, hdot]
  have hqmul : q * (q + q⁻¹) ≠ 0 := mul_ne_zero hq hq2
  calc
    (q * (q + q⁻¹))⁻¹ * (q * (q + q⁻¹) * qSingletVec q p)
        = ((q * (q + q⁻¹))⁻¹ * (q * (q + q⁻¹))) * qSingletVec q p := by ring
    _ = qSingletVec q p := by rw [inv_mul_cancel₀ hqmul, one_mul]

/-- The column space of `qAntisymmetrizer q` is the line spanned by `qSingletVec q` whenever
`q ≠ 0` and `q + q⁻¹ ≠ 0`. -/
theorem qAntisymmetrizer_range_eq_span {q : 𝕜} (hq : q ≠ 0) (hq2 : q + q⁻¹ ≠ 0) :
    LinearMap.range (qAntisymmetrizer q).mulVecLin = Submodule.span 𝕜 {qSingletVec q} := by
  apply le_antisymm
  · rintro y ⟨v, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨(q * (q + q⁻¹))⁻¹ * dotProduct (qSingletVec q) v, ?_⟩
    ext p
    rw [Matrix.mulVecLin_apply, qAntisymmetrizer_eq_vecMulVec hq hq2, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, op_smul_eq_smul]
    ring
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨qSingletVec q, by
      rw [Matrix.mulVecLin_apply, qAntisymmetrizer_mulVec_qSingletVec hq hq2]⟩

/-- Matrix rank of `qAntisymmetrizer q` equals `1` whenever `q ≠ 0` and `q + q⁻¹ ≠ 0`. -/
theorem qAntisymmetrizer_rank {q : 𝕜} (hq : q ≠ 0) (hq2 : q + q⁻¹ ≠ 0) :
    (qAntisymmetrizer q).rank = 1 := by
  have hne : qSingletVec q ≠ 0 := by
    intro h
    have h01 := congrFun h (0, 1)
    simp at h01
  rw [Matrix.rank, qAntisymmetrizer_range_eq_span hq hq2, finrank_span_singleton hne]

end QuantumAntisymmetrizer

section SpinHalfBridge

/-- Canonical `ℂ`-basis of `L_1^ε ⊗ L_1^δ` indexed by `Fin 2 × Fin 2`, sending `(i, j)` to
`v_i ⊗ v_j`. -/
noncomputable def spinHalfTensorBasis (q : ℂ) [Fact (q ≠ 0)] (ε δ : ℤˣ) :
    Module.Basis (Fin 2 × Fin 2) ℂ
      (Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ)) :=
  ((LadderModule.basis q 1 ε).tensorProduct (LadderModule.basis q 1 δ)).map
    (BialgebraModule.tensorEquiv ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ)).symm

/-- Unfolding definition of `spinHalfTensorBasis`. -/
theorem spinHalfTensorBasis_def (q : ℂ) [Fact (q ≠ 0)] (ε δ : ℤˣ) :
    spinHalfTensorBasis q ε δ =
      ((LadderModule.basis q 1 ε).tensorProduct (LadderModule.basis q 1 δ)).map
        (BialgebraModule.tensorEquiv ℂ (UqSl2 q)
          (LadderModule q 1 ε) (LadderModule q 1 δ)).symm := by
  rw [spinHalfTensorBasis]

/-- Evaluation of `spinHalfTensorBasis q ε δ` on `(i, j)` yields the pure tensor
`vec q 1 ε i ⊗ vec q 1 δ j`. -/
@[simp]
theorem spinHalfTensorBasis_apply (q : ℂ) [Fact (q ≠ 0)] (ε δ : ℤˣ) (p : Fin 2 × Fin 2) :
    spinHalfTensorBasis q ε δ p =
      tmul ℂ (UqSl2 q) (vec q 1 ε p.1) (vec q 1 δ p.2) := by
  rcases p with ⟨i, j⟩
  rw [spinHalfTensorBasis_def, Module.Basis.map_apply, Module.Basis.tensorProduct_apply,
    tensorEquiv_symm_tmul, vec_coe, vec_coe]

/-- Coordinate extraction in `spinHalfTensorBasis q ε δ` on a pure tensor of basis vectors. -/
@[simp]
theorem spinHalfTensorBasis_repr_tmul_vec (q : ℂ) [Fact (q ≠ 0)] (ε δ : ℤˣ)
    (i j : Fin 2) (p : Fin 2 × Fin 2) :
    (spinHalfTensorBasis q ε δ).repr
        (tmul ℂ (UqSl2 q) (vec q 1 ε i) (vec q 1 δ j)) p =
      if (i, j) = p then 1 else 0 := by
  have hEq : tmul ℂ (UqSl2 q) (vec q 1 ε i) (vec q 1 δ j) =
      spinHalfTensorBasis q ε δ (i, j) := (spinHalfTensorBasis_apply q ε δ (i, j)).symm
  rw [hEq, Module.Basis.repr_self, Finsupp.single_apply]

/-- Canonical `ℂ`-algebra isomorphism identifying `Module.End ℂ (L_1^ε ⊗ L_1^δ)` with
`Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ` in the tensor-product basis `spinHalfTensorBasis`. -/
noncomputable def spinHalfTensorEndEquiv (q : ℂ) [Fact (q ≠ 0)] (ε δ : ℤˣ) :
    Module.End ℂ (Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ)) ≃ₐ[ℂ]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  LinearMap.toMatrixAlgEquiv (spinHalfTensorBasis q ε δ)

/-- Unfolding definition of `spinHalfTensorEndEquiv`. -/
theorem spinHalfTensorEndEquiv_def (q : ℂ) [Fact (q ≠ 0)] (ε δ : ℤˣ) :
    spinHalfTensorEndEquiv q ε δ = LinearMap.toMatrixAlgEquiv (spinHalfTensorBasis q ε δ) := by
  rw [spinHalfTensorEndEquiv]

/-- Entrywise matrix representation of an endomorphism under `spinHalfTensorEndEquiv`. -/
theorem spinHalfTensorEndEquiv_apply_entry (q : ℂ) [Fact (q ≠ 0)] (ε δ : ℤˣ)
    (φ : Module.End ℂ (Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ)))
    (p r : Fin 2 × Fin 2) :
    spinHalfTensorEndEquiv q ε δ φ p r =
      (spinHalfTensorBasis q ε δ).repr (φ (spinHalfTensorBasis q ε δ r)) p := by
  rw [spinHalfTensorEndEquiv_def, LinearMap.toMatrixAlgEquiv_apply]

private theorem generic_unit_mul_ne_zero {q : ℂ} (hq : IsGenericQuantumParameter q) (δ : ℤˣ) :
    (δ : ℂ) * q ≠ 0 := by
  have hδ : (δ : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or δ with rfl | rfl <;> norm_num
  exact mul_ne_zero hδ hq.ne_zero

private theorem generic_unit_mul_add_inv_ne_zero {q : ℂ} (hq : IsGenericQuantumParameter q)
    (δ : ℤˣ) :
    (δ : ℂ) * q + ((δ : ℂ) * q)⁻¹ ≠ 0 := by
  have ha0 : (δ : ℂ) * q ≠ 0 := generic_unit_mul_ne_zero hq δ
  intro h
  have hsq : ((δ : ℂ) * q) ^ 2 = -1 := by
    have hm := congrArg (((δ : ℂ) * q) * ·) h
    simp only [mul_add, mul_inv_cancel₀ ha0, mul_zero] at hm
    linear_combination hm
  have hδ2 : (δ : ℂ) ^ 2 = 1 := units_int_cast_sq δ
  have h4 : q ^ 4 = 1 := by
    calc
      q ^ 4 = ((δ : ℂ) ^ 2) ^ 2 * q ^ 4 := by rw [hδ2]; ring
      _ = (((δ : ℂ) * q) ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [hsq]
      _ = 1 := by norm_num
  exact hq.pow_ne_one (by norm_num : 0 < 4) h4

/-- **Exact singlet projector identification**: for any generic parameter `q` and signs `ε, δ`,
the matrix of the `j = 1` Clebsch--Gordan singlet projector
`clebschGordanInclusion hq 1 ∘ clebschGordanProjection hq 1` in `spinHalfTensorBasis q ε δ` is
identically `qAntisymmetrizer ((δ : ℂ) * q)`. -/
theorem spinHalfTensorEndEquiv_singletProjector {q : ℂ} [Fact (q ≠ 0)]
    (hq : IsGenericQuantumParameter q) (ε δ : ℤˣ) :
    spinHalfTensorEndEquiv q ε δ
        (((clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 1).comp
          (clebschGordanProjection (m := 1) (n := 1) (ε := ε) (δ := δ) hq 1)).restrictScalars ℂ) =
      qAntisymmetrizer ((δ : ℂ) * q) := by
  let a : ℂ := (δ : ℂ) * q
  have ha0 : a ≠ 0 := generic_unit_mul_ne_zero hq δ
  have ha2 : a + a⁻¹ ≠ 0 := generic_unit_mul_add_inv_ne_zero hq δ
  have hδ2 : (δ : ℂ) ^ 2 = 1 := units_int_cast_sq δ
  have haInv : a⁻¹ = (δ : ℂ) * q⁻¹ := by
    dsimp only [a]
    rw [mul_inv]
    have hδinv : (δ : ℂ)⁻¹ = (δ : ℂ) := by
      rcases Int.units_eq_one_or δ with rfl | rfl <;> norm_num
    rw [hδinv]
  let P₁ : Module.End ℂ (Tensor ℂ (UqSl2 q) (LadderModule q 1 ε) (LadderModule q 1 δ)) :=
    ((clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 1).comp
      (clebschGordanProjection (m := 1) (n := 1) (ε := ε) (δ := δ) hq 1)).restrictScalars ℂ
  have hP₁_trip : ∀ x : LadderModule q 2 (ε * δ),
      P₁ (clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 0 x) = 0 := by
    intro x
    change clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 1
      (clebschGordanProjection (m := 1) (n := 1) (ε := ε) (δ := δ) hq 1
        (clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 0 x)) = 0
    rw [clebschGordanProjection_inclusion_of_ne hq (by decide : (1 : Fin 2) ≠ 0), map_zero]
  have hP₁_sing : ∀ x : LadderModule q 0 (ε * δ),
      P₁ (clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 1 x) =
        clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 1 x := by
    intro x
    change clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 1
      (clebschGordanProjection (m := 1) (n := 1) (ε := ε) (δ := δ) hq 1
        (clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 1 x)) =
      clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 1 x
    rw [clebschGordanProjection_inclusion_self]
  let b := spinHalfTensorBasis q ε δ
  have hb00 : b (0, 0) = clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 0
      (vec q 2 (ε * δ) 0) := by
    have h0 := clebschGordanInclusion_vec_zero (m := 1) (n := 1) (ε := ε) (δ := δ) hq 0
    simp only [Fin.val_zero, clebschGordanVector_spinHalf_zero] at h0
    rw [h0]
    exact spinHalfTensorBasis_apply q ε δ (0, 0)
  have hb11 : b (1, 1) = (δ : ℂ) •
      clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 0
        (vec q 2 (ε * δ) 2) := by
    rw [clebschGordanInclusion_spinHalf_triplet_vec_two hq ε δ, smul_smul, ← sq, hδ2, one_smul]
    exact spinHalfTensorBasis_apply q ε δ (1, 1)
  have hw1 : clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 1
      (vec q 0 (ε * δ) 0) = b (0, 1) - a • b (1, 0) := by
    have h1 := clebschGordanInclusion_vec_zero (m := 1) (n := 1) (ε := ε) (δ := δ) hq 1
    simp only [Fin.val_one, clebschGordanVector_spinHalf_one hq.sub_inv_ne_zero ε δ] at h1
    rw [h1]
    simp only [b, spinHalfTensorBasis_apply, a, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one]
  have hu1 : clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 0
      (vec q 2 (ε * δ) 1) = a⁻¹ • b (1, 0) + b (0, 1) := by
    rw [clebschGordanInclusion_spinHalf_triplet_vec_one hq ε δ, ← haInv]
    simp only [b, spinHalfTensorBasis_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one]
  have hP₁_b00 : P₁ (b (0, 0)) = 0 := by
    rw [hb00, hP₁_trip]
  have hP₁_b11 : P₁ (b (1, 1)) = 0 := by
    rw [hb11, map_smul, hP₁_trip, smul_zero]
  have hP₁_w1 : P₁ (b (0, 1) - a • b (1, 0)) = b (0, 1) - a • b (1, 0) := by
    rw [← hw1, hP₁_sing]
  have hP₁_u1 : P₁ (a⁻¹ • b (1, 0) + b (0, 1)) = 0 := by
    rw [← hu1, hP₁_trip]
  have hb01_decomp : b (0, 1) =
      (a + a⁻¹)⁻¹ • (a⁻¹ • (b (0, 1) - a • b (1, 0)) + a • (a⁻¹ • b (1, 0) + b (0, 1))) := by
    have hcomb :
        a⁻¹ • (b (0, 1) - a • b (1, 0)) + a • (a⁻¹ • b (1, 0) + b (0, 1)) =
          (a + a⁻¹) • b (0, 1) := by
      rw [smul_sub, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha0, mul_inv_cancel₀ ha0,
        one_smul, add_comm (b (1, 0)), sub_add_add_cancel, ← add_smul, add_comm a⁻¹ a]
    rw [hcomb, smul_smul, inv_mul_cancel₀ ha2, one_smul]
  have hb10_decomp : b (1, 0) =
      (a + a⁻¹)⁻¹ • ((a⁻¹ • b (1, 0) + b (0, 1)) - (b (0, 1) - a • b (1, 0))) := by
    have hcomb :
        (a⁻¹ • b (1, 0) + b (0, 1)) - (b (0, 1) - a • b (1, 0)) = (a + a⁻¹) • b (1, 0) := by
      rw [add_comm (a⁻¹ • b (1, 0)), add_sub_sub_cancel, ← add_smul, add_comm a⁻¹ a]
    rw [hcomb, smul_smul, inv_mul_cancel₀ ha2, one_smul]
  have hP₁_b01 : P₁ (b (0, 1)) =
      ((a + a⁻¹)⁻¹ * a⁻¹) • b (0, 1) + (-(a + a⁻¹)⁻¹) • b (1, 0) := by
    conv_lhs => rw [hb01_decomp]
    rw [map_smul, map_add, map_smul, map_smul, hP₁_w1, hP₁_u1, smul_zero, add_zero,
      smul_sub, smul_smul, inv_mul_cancel₀ ha0, one_smul, smul_sub, smul_smul,
      sub_eq_add_neg, ← neg_smul]
  have hP₁_b10 : P₁ (b (1, 0)) =
      (-(a + a⁻¹)⁻¹) • b (0, 1) + ((a + a⁻¹)⁻¹ * a) • b (1, 0) := by
    conv_lhs => rw [hb10_decomp]
    rw [map_smul, map_sub, hP₁_u1, hP₁_w1, zero_sub, neg_sub, smul_sub, smul_smul,
      sub_eq_add_neg, add_comm, ← neg_smul]
  ext p r
  rw [spinHalfTensorEndEquiv_apply_entry]
  fin_cases r
  · change b.repr (P₁ (b (0, 0))) p = qAntisymmetrizer a p (0, 0)
    rw [hP₁_b00, map_zero]
    fin_cases p <;> simp
  · change b.repr (P₁ (b (0, 1))) p = qAntisymmetrizer a p (0, 1)
    rw [hP₁_b01, map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, Module.Basis.repr_self, Module.Basis.repr_self]
    fin_cases p <;> simp [a]
  · change b.repr (P₁ (b (1, 0))) p = qAntisymmetrizer a p (1, 0)
    rw [hP₁_b10, map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, Module.Basis.repr_self, Module.Basis.repr_self]
    fin_cases p <;> simp [a]
  · change b.repr (P₁ (b (1, 1))) p = qAntisymmetrizer a p (1, 1)
    rw [hP₁_b11, map_zero]
    fin_cases p <;> simp

/-- **Exact triplet projector identification**: for any generic parameter `q` and signs `ε, δ`,
the matrix of the `j = 0` Clebsch--Gordan triplet projector
`clebschGordanInclusion hq 0 ∘ clebschGordanProjection hq 0` in `spinHalfTensorBasis q ε δ` is
identically `1 - qAntisymmetrizer ((δ : ℂ) * q)`. -/
theorem spinHalfTensorEndEquiv_tripletProjector {q : ℂ} [Fact (q ≠ 0)]
    (hq : IsGenericQuantumParameter q) (ε δ : ℤˣ) :
    spinHalfTensorEndEquiv q ε δ
        (((clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 0).comp
          (clebschGordanProjection (m := 1) (n := 1) (ε := ε) (δ := δ) hq 0)).restrictScalars ℂ) =
      1 - qAntisymmetrizer ((δ : ℂ) * q) := by
  have hsum := sum_clebschGordanInclusion_comp_projection (q := q) (m := 1) (n := 1)
    (ε := ε) (δ := δ) hq
  have hsum2 :
      (clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 0).comp
        (clebschGordanProjection (m := 1) (n := 1) (ε := ε) (δ := δ) hq 0) +
      (clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 1).comp
        (clebschGordanProjection (m := 1) (n := 1) (ε := ε) (δ := δ) hq 1) = LinearMap.id := by
    rw [← hsum]
    exact (Fin.sum_univ_two (f := fun j : Fin 2 ↦
      (clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq j).comp
        (clebschGordanProjection (m := 1) (n := 1) (ε := ε) (δ := δ) hq j))).symm
  have hP0 :
      ((clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 0).comp
        (clebschGordanProjection (m := 1) (n := 1) (ε := ε) (δ := δ) hq 0)).restrictScalars ℂ =
      (1 : Module.End ℂ _) -
        ((clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 1).comp
          (clebschGordanProjection (m := 1) (n := 1) (ε := ε) (δ :=
            δ) hq 1)).restrictScalars ℂ := by
    ext x
    have hx := DFunLike.congr_fun hsum2 x
    simp only [LinearMap.add_apply, LinearMap.id_apply] at hx
    simp only [LinearMap.sub_apply, one_apply_eq_self, LinearMap.restrictScalars_apply]
    exact eq_sub_of_add_eq hx
  rw [hP0, map_sub, map_one, spinHalfTensorEndEquiv_singletProjector hq ε δ]

/-- **Main spin-$1/2$ Clebsch--Gordan / `UqGl2` singlet bridge**:
for every generic parameter `q` and signs `ε, δ`, the spin-$1/2$ Clebsch--Gordan singlet
projector maps under `spinHalfTensorEndEquiv` to the rank-one idempotent `qAntisymmetrizer (δ * q)`
fixing `qSingletVec (δ * q)`, with unit trace `tr12 = 1`, complementary triplet projector
`1 - qAntisymmetrizer (δ * q)`, and classical specialization `qAntisymmetrizer 1 = pMinus ℂ`. -/
theorem spinHalfTensor_pMinus_singlet_bridge {q : ℂ} [Fact (q ≠ 0)]
    (hq : IsGenericQuantumParameter q) (ε δ : ℤˣ) :
    spinHalfTensorEndEquiv q ε δ
        (((clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 1).comp
          (clebschGordanProjection (m := 1) (n := 1) (ε := ε) (δ := δ) hq 1)).restrictScalars ℂ) =
      qAntisymmetrizer ((δ : ℂ) * q) ∧
    qAntisymmetrizer ((δ : ℂ) * q) * qAntisymmetrizer ((δ : ℂ) * q) =
      qAntisymmetrizer ((δ : ℂ) * q) ∧
    tr12 (qAntisymmetrizer ((δ : ℂ) * q)) = 1 ∧
    (qAntisymmetrizer ((δ : ℂ) * q)).rank = 1 ∧
    qAntisymmetrizer ((δ : ℂ) * q) *ᵥ qSingletVec ((δ : ℂ) * q) =
      qSingletVec ((δ : ℂ) * q) ∧
    qAntisymmetrizer (1 : ℂ) = pMinus ℂ := by
  have ha0 : (δ : ℂ) * q ≠ 0 := generic_unit_mul_ne_zero hq δ
  have ha2 : (δ : ℂ) * q + ((δ : ℂ) * q)⁻¹ ≠ 0 := generic_unit_mul_add_inv_ne_zero hq δ
  exact ⟨spinHalfTensorEndEquiv_singletProjector hq ε δ,
    qAntisymmetrizer_mul_self ha0 ha2,
    tr12_qAntisymmetrizer ha2,
    qAntisymmetrizer_rank ha0 ha2,
    qAntisymmetrizer_mulVec_qSingletVec ha0 ha2,
    qAntisymmetrizer_one⟩

/-- Trace specialization of the spin-$1/2$ bridge: the singlet projector has total matrix trace
`1` and the triplet projector has total matrix trace `3`. -/
theorem spinHalfTensor_pMinus_tr12_singlet_trace {q : ℂ} [Fact (q ≠ 0)]
    (hq : IsGenericQuantumParameter q) (ε δ : ℤˣ) :
    tr12 (spinHalfTensorEndEquiv q ε δ
        (((clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 1).comp
          (clebschGordanProjection (m := 1) (n := 1) (ε := ε) (δ := δ) hq 1)).restrictScalars ℂ)) =
      1 ∧
    tr12 (spinHalfTensorEndEquiv q ε δ
        (((clebschGordanInclusion (m := 1) (n := 1) (ε := ε) (δ := δ) hq 0).comp
          (clebschGordanProjection (m := 1) (n := 1) (ε := ε) (δ := δ) hq 0)).restrictScalars ℂ)) =
      3 := by
  have ha2 : (δ : ℂ) * q + ((δ : ℂ) * q)⁻¹ ≠ 0 := generic_unit_mul_add_inv_ne_zero hq δ
  have h1 : tr12 (qAntisymmetrizer ((δ : ℂ) * q)) = 1 := tr12_qAntisymmetrizer ha2
  refine ⟨?_, ?_⟩
  · rw [spinHalfTensorEndEquiv_singletProjector hq ε δ, h1]
  · rw [spinHalfTensorEndEquiv_tripletProjector hq ε δ]
    have htr_sub : ∀ M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        tr12 (M - N) = tr12 M - tr12 N := by
      intro M N
      simp only [tr12_def, Matrix.sub_apply, Finset.sum_sub_distrib]
    have htr_one : tr12 (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 4 := by
      simp only [tr12_def, Matrix.one_apply, ↓reduceIte, Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num
    rw [htr_sub, htr_one, h1]
    norm_num

/-- Non-degenerate concrete witness at `q = 2` (`ε = 1`, `δ = 1`): `2 : ℂ` is a generic quantum
parameter, the `j = 1` singlet projector maps to `qAntisymmetrizer 2` of rank `1` and trace `1`,
and `qAntisymmetrizer 2` is genuinely deformed away from both `0` and the classical projector
`pMinus ℂ`. -/
theorem spinHalfTensor_singlet_nondegenerate_witness :
    ∃ (hq : IsGenericQuantumParameter (2 : ℂ)) (hf : Fact ((2 : ℂ) ≠ 0)),
      let _ := hf
      spinHalfTensorEndEquiv (2 : ℂ) 1 1
          (((clebschGordanInclusion (m := 1) (n := 1) (ε := 1) (δ := 1) hq 1).comp
            (clebschGordanProjection (m := 1) (n := 1) (ε := 1) (δ := 1) hq 1)).restrictScalars ℂ) =
        qAntisymmetrizer (2 : ℂ) ∧
      qAntisymmetrizer (2 : ℂ) ≠ 0 ∧
      qAntisymmetrizer (2 : ℂ) ≠ pMinus ℂ ∧
      (qAntisymmetrizer (2 : ℂ)).rank = 1 ∧
      tr12 (qAntisymmetrizer (2 : ℂ)) = 1 ∧
      qAntisymmetrizer (2 : ℂ) (0, 1) (0, 1) = (5 : ℂ)⁻¹ ∧
      qAntisymmetrizer (2 : ℂ) (1, 0) (1, 0) = 4 / 5 := by
  have hq : IsGenericQuantumParameter (2 : ℂ) := by
    rw [isGenericQuantumParameter_iff]
    refine ⟨by norm_num, fun n hn hpow ↦ ?_⟩
    have hnat : ((2 ^ n : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by simpa using hpow
    have hEq : 2 ^ n = 1 := Nat.cast_injective hnat
    have hge : 2 ≤ 2 ^ n := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have hf : Fact ((2 : ℂ) ≠ 0) := ⟨by norm_num⟩
  refine ⟨hq, hf, ?_⟩
  let _ := hf
  have hbridge := spinHalfTensor_pMinus_singlet_bridge (q := (2 : ℂ)) hq 1 1
  simp only [Units.val_one, Int.cast_one, one_mul] at hbridge
  have h01 : qAntisymmetrizer (2 : ℂ) (0, 1) (0, 1) = (5 : ℂ)⁻¹ := by
    simp [qAntisymmetrizer_apply]
    norm_num
  have h10 : qAntisymmetrizer (2 : ℂ) (1, 0) (1, 0) = 4 / 5 := by
    simp [qAntisymmetrizer_apply]
    norm_num
  have hne0 : qAntisymmetrizer (2 : ℂ) ≠ 0 := by
    intro h
    have he := congrFun (congrFun h (0, 1)) (0, 1)
    rw [h01, Matrix.zero_apply] at he
    norm_num at he
  have hnep : qAntisymmetrizer (2 : ℂ) ≠ pMinus ℂ := by
    intro h
    have he := congrFun (congrFun h (0, 1)) (0, 1)
    rw [h01] at he
    simp at he
  exact ⟨hbridge.1, hne0, hnep, hbridge.2.2.2.1, hbridge.2.2.1, h01, h10⟩

end SpinHalfBridge

end Algebra.QuantumSixJInterop
