module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.RingTheory.CyclicCohomology.ConnesOperator

import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Data.Fin.Basic

/-!
# Hochschild Homology, Cyclic Homology, and Chain-Level Mixed Operators

For a commutative ring `R` and an `R`-algebra `A`, the standard degree-`n` Hochschild chain
module is `C_n(A) = A^{⊗ (n + 1)}`, realized canonically via `PiTensorProduct` as
`⨂[R] (_ : Fin (n + 1)), A`. Transposing the multilinear cochain operators of
`TauCeti.RingTheory.CyclicCohomology.{Cochain, ConnesOperator}` through `PiTensorProduct.lift`
yields the chain-level Hochschild boundary `b_n`, bar boundary `b'_n`, signed cyclic operator
`t_n`, cyclic norm `N_n`, bar contraction `s_n`, Connes' operator `B_n`, and unnormalized cyclic
row homotopy `H̃_n`.

Because `b_n ∘ (1 - t_{n+1}) = (1 - t_n) ∘ b'_n`, the Hochschild boundary descends to Connes'
cyclic chain quotient `C^λ_n(A) = C_n(A) / im(1 - t_n)`. This module defines Hochschild homology
`HH_n(A)` and cyclic homology `HC_n(A)`, constructs the natural comparison maps
`I_n : HH_n(A) → HC_n(A)` and `B_n : HC_n(A) → HH_{n+1}(A)` with `I_{n+1} ∘ B_n = 0`, and proves
surjectivity of `I_1`.

## Main declarations

* `TauCeti.hochschildChains`, `TauCeti.hochschildChainFace`, `TauCeti.hochschildBoundary`,
  `TauCeti.barBoundary`, `TauCeti.cyclicChainOperator`, `TauCeti.cyclicChainNorm`,
  `TauCeti.barChainContraction`, `TauCeti.connesChainB`,
  `TauCeti.unnormalizedCyclicChainRowHomotopy`.
* `TauCeti.hochschildBoundary_comp_hochschildBoundary`,
  `TauCeti.barBoundary_comp_barBoundary`, `TauCeti.cyclicChainOperator_pow_eq_one`,
  `TauCeti.hochschildBoundary_comp_one_sub_cyclicChainOperator`,
  `TauCeti.cyclicChainNorm_comp_hochschildBoundary`,
  `TauCeti.barChainContraction_comp_barBoundary_add`, `TauCeti.connesChainB_comp_connesChainB`,
  `TauCeti.connesChainB_comp_hochschildBoundary_add`,
  `TauCeti.connesChainB_sub_eq_hochschildBoundary_of_apply_one_sub`.
* `TauCeti.hochschildCycles`, `TauCeti.hochschildBoundaries`, `TauCeti.hochschildHomology`,
  `TauCeti.cyclicRelSubmodule`, `TauCeti.cyclicChains`, `TauCeti.cyclicBoundary`,
  `TauCeti.cyclicCycles`, `TauCeti.cyclicBoundaries`, `TauCeti.cyclicHomology`.
* `TauCeti.hochschildHomology.toCyclic`, `TauCeti.cyclicHomology.connesB`,
  `TauCeti.hochschildHomology.toCyclic_comp_connesB`,
  `TauCeti.hochschildHomology.toCyclic_one_surjective`.
-/

public section

noncomputable section

open PiTensorProduct
open scoped BigOperators TensorProduct

namespace TauCeti

/-! ### Standard Hochschild and cyclic chain operators -/

section ChainOperators

variable (R A : Type*) [CommRing R]

/-- The degree-`n` standard Hochschild chain module `C_n(A) = A^{⊗ (n + 1)}` over `R`. -/
abbrev hochschildChains [AddCommGroup A] [Module R A] (n : ℕ) :=
  ⨂[R] (_ : Fin (n + 1)), A

section LinearOps

variable [AddCommGroup A] [Module R A]

/-- The signed cyclic chain operator `t_n : C_n(A) → C_n(A)` sending
`a₀ ⊗ ⋯ ⊗ aₙ` to `(-1)^n • (aₙ ⊗ a₀ ⊗ ⋯ ⊗ aₙ₋₁)`. -/
def cyclicChainOperator (n : ℕ) : Module.End R (hochschildChains R A n) :=
  PiTensorProduct.lift (cyclicOperator R A (hochschildChains R A n) n (tprod R))

/-- Explicit definition of `TauCeti.cyclicChainOperator`. -/
theorem cyclicChainOperator_def (n : ℕ) :
    cyclicChainOperator R A n =
      PiTensorProduct.lift (cyclicOperator R A (hochschildChains R A n) n (tprod R)) := (rfl)

/-- Evaluation of `TauCeti.cyclicChainOperator` on a pure tensor. -/
@[simp]
theorem cyclicChainOperator_tprod {n : ℕ} (a : Fin (n + 1) → A) :
    cyclicChainOperator R A n (tprod R a) =
      (-1 : ℤ) ^ n • tprod R (a ∘ (finRotate (n + 1)).symm) := by
  rw [cyclicChainOperator_def, PiTensorProduct.lift.tprod, cyclicOperator_apply]

/-- The cyclic chain norm `N_n = ∑_{k=0}^n t_n^k : C_n(A) → C_n(A)`. -/
def cyclicChainNorm (n : ℕ) : Module.End R (hochschildChains R A n) :=
  ∑ k ∈ Finset.range (n + 1), cyclicChainOperator R A n ^ k

/-- Explicit definition of `TauCeti.cyclicChainNorm`. -/
theorem cyclicChainNorm_def (n : ℕ) :
    cyclicChainNorm R A n = ∑ k ∈ Finset.range (n + 1), cyclicChainOperator R A n ^ k := (rfl)

/-- The unnormalized cyclic chain row homotopy `H̃_n = ∑_{j=0}^n ∑_{k=0}^{j-1} t_n^k`. -/
def unnormalizedCyclicChainRowHomotopy (n : ℕ) : Module.End R (hochschildChains R A n) :=
  ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range j, cyclicChainOperator R A n ^ k

/-- Explicit double-sum definition of `TauCeti.unnormalizedCyclicChainRowHomotopy`. -/
theorem unnormalizedCyclicChainRowHomotopy_def (n : ℕ) :
    unnormalizedCyclicChainRowHomotopy R A n =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range j, cyclicChainOperator R A n ^ k := (rfl)

/-- Powers of the cyclic chain operator evaluate via powers of `finRotate`. -/
theorem cyclicChainOperator_pow_tprod {n : ℕ} (k : ℕ) (a : Fin (n + 1) → A) :
    (cyclicChainOperator R A n ^ k) (tprod R a) =
      (-1 : ℤ) ^ (n * k) • tprod R (a ∘ (finRotate (n + 1) ^ k).symm) := by
  induction k generalizing a with
  | zero =>
    simp [Equiv.Perm.one_def]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_zsmul, cyclicChainOperator_tprod, smul_smul,
      ← pow_add, mul_add_one, add_comm (n * k), pow_succ', Equiv.Perm.mul_def, Equiv.symm_trans,
      Equiv.coe_trans, Function.comp_assoc]

/-- The cyclic chain operator in degree `0` is the identity. -/
@[simp]
theorem cyclicChainOperator_zero : cyclicChainOperator R A 0 = 1 := by
  apply PiTensorProduct.ext
  ext a
  simp

/-- The cyclic chain norm in degree `0` is the identity. -/
@[simp]
theorem cyclicChainNorm_zero : cyclicChainNorm R A 0 = 1 := by
  simp [cyclicChainNorm_def]

/-- Evaluation of `TauCeti.cyclicChainNorm` on a pure tensor. -/
theorem cyclicChainNorm_tprod {n : ℕ} (a : Fin (n + 1) → A) :
    cyclicChainNorm R A n (tprod R a) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n * k) • tprod R (a ∘ (finRotate (n + 1) ^ k).symm) := by
  simp [cyclicChainNorm_def, LinearMap.sum_apply, cyclicChainOperator_pow_tprod]

/-- The cyclic chain norm is the transpose of the cochain cyclic norm. -/
theorem cyclicChainNorm_eq_lift (n : ℕ) :
    cyclicChainNorm R A n =
      PiTensorProduct.lift (cyclicNorm R A (hochschildChains R A n) n (tprod R)) := by
  apply PiTensorProduct.ext
  ext a
  simp [cyclicChainNorm_tprod, cyclicNorm_apply]

/-- The cyclic chain operator has order dividing `n + 1`: `t_n^{n+1} = 1`. -/
theorem cyclicChainOperator_pow_eq_one (n : ℕ) : cyclicChainOperator R A n ^ (n + 1) = 1 := by
  have hrot : finRotate (n + 1) ^ (n + 1) = 1 :=
    Equiv.ext fun c ↦ Fin.ext <| by
      rw [Fin.coe_finRotate_pow, Nat.add_mod_right, Nat.mod_eq_of_lt c.isLt, Equiv.Perm.one_apply]
  apply PiTensorProduct.ext
  ext a
  simp only [LinearMap.compMultilinearMap_apply, cyclicChainOperator_pow_tprod, hrot,
    (Nat.even_mul_succ_self n).neg_one_pow, one_smul, Equiv.Perm.one_def, Equiv.refl_symm,
    Equiv.coe_refl, Function.comp_id, one_apply_eq_self]

/-- Left absorption: `t_n * N_n = N_n`. -/
@[simp]
theorem cyclicChainOperator_mul_cyclicChainNorm (n : ℕ) :
    cyclicChainOperator R A n * cyclicChainNorm R A n = cyclicChainNorm R A n := by
  have h := (Finset.sum_range_succ' (fun k ↦ cyclicChainOperator R A n ^ k) (n + 1)).symm.trans
    (Finset.sum_range_succ (fun k ↦ cyclicChainOperator R A n ^ k) (n + 1))
  rw [cyclicChainOperator_pow_eq_one, pow_zero, add_left_inj] at h
  simpa only [cyclicChainNorm_def, Finset.mul_sum, pow_succ'] using h

/-- Right absorption: `N_n * t_n = N_n`. -/
@[simp]
theorem cyclicChainNorm_mul_cyclicChainOperator (n : ℕ) :
    cyclicChainNorm R A n * cyclicChainOperator R A n = cyclicChainNorm R A n := by
  have h := (Finset.sum_range_succ' (fun k ↦ cyclicChainOperator R A n ^ k) (n + 1)).symm.trans
    (Finset.sum_range_succ (fun k ↦ cyclicChainOperator R A n ^ k) (n + 1))
  rw [cyclicChainOperator_pow_eq_one, pow_zero, add_left_inj] at h
  simpa only [cyclicChainNorm_def, Finset.sum_mul, pow_succ] using h

/-- Left annihilation: `(1 - t_n) * N_n = 0`. -/
@[simp]
theorem one_sub_cyclicChainOperator_mul_cyclicChainNorm (n : ℕ) :
    (1 - cyclicChainOperator R A n) * cyclicChainNorm R A n = 0 := by
  rw [sub_mul, one_mul, cyclicChainOperator_mul_cyclicChainNorm, sub_self]

/-- Right annihilation: `N_n * (1 - t_n) = 0`. -/
@[simp]
theorem cyclicChainNorm_mul_one_sub_cyclicChainOperator (n : ℕ) :
    cyclicChainNorm R A n * (1 - cyclicChainOperator R A n) = 0 := by
  rw [mul_sub, mul_one, cyclicChainNorm_mul_cyclicChainOperator, sub_self]

/-- Denominator-free left horizontal splitting `(1 - t_n) H̃_n = (n + 1) • 1 - N_n`. -/
theorem one_sub_cyclicChainOperator_mul_unnormalizedCyclicChainRowHomotopy (n : ℕ) :
    (1 - cyclicChainOperator R A n) * unnormalizedCyclicChainRowHomotopy R A n =
      (n + 1 : R) • 1 - cyclicChainNorm R A n := by
  rw [unnormalizedCyclicChainRowHomotopy_def, Finset.mul_sum]
  simp only [mul_neg_geom_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    ← cyclicChainNorm_def]
  rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_add, Nat.cast_one]

/-- Denominator-free right horizontal splitting `H̃_n (1 - t_n) = (n + 1) • 1 - N_n`. -/
theorem unnormalizedCyclicChainRowHomotopy_mul_one_sub_cyclicChainOperator (n : ℕ) :
    unnormalizedCyclicChainRowHomotopy R A n * (1 - cyclicChainOperator R A n) =
      (n + 1 : R) • 1 - cyclicChainNorm R A n := by
  rw [unnormalizedCyclicChainRowHomotopy_def, Finset.sum_mul]
  simp only [geom_sum_mul_neg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    ← cyclicChainNorm_def]
  rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_add, Nat.cast_one]

end LinearOps

section RingOps

variable [Ring A] [Algebra R A]

/-- The `i`-th Hochschild face map `d_i : C_{n+1}(A) → C_n(A)` on chains. -/
def hochschildChainFace (n : ℕ) (i : Fin (n + 2)) :
    hochschildChains R A (n + 1) →ₗ[R] hochschildChains R A n :=
  PiTensorProduct.lift (hochschildCoface R A (hochschildChains R A n) i (tprod R))

/-- Explicit definition of `TauCeti.hochschildChainFace`. -/
theorem hochschildChainFace_def (n : ℕ) (i : Fin (n + 2)) :
    hochschildChainFace R A n i =
      PiTensorProduct.lift (hochschildCoface R A (hochschildChains R A n) i (tprod R)) := (rfl)

/-- Evaluation of `TauCeti.hochschildChainFace` on a pure tensor. -/
@[simp]
theorem hochschildChainFace_tprod {n : ℕ} (i : Fin (n + 2)) (a : Fin (n + 2) → A) :
    hochschildChainFace R A n i (tprod R a) = tprod R (hochschildFace i a) := by
  rw [hochschildChainFace_def, PiTensorProduct.lift.tprod, hochschildCoface_apply]

/-- The Hochschild boundary `b_n : C_{n+1}(A) → C_n(A)`. -/
def hochschildBoundary (n : ℕ) :
    hochschildChains R A (n + 1) →ₗ[R] hochschildChains R A n :=
  PiTensorProduct.lift (hochschildCoboundary R A (hochschildChains R A n) n (tprod R))

/-- Explicit definition of `TauCeti.hochschildBoundary`. -/
theorem hochschildBoundary_def (n : ℕ) :
    hochschildBoundary R A n =
      PiTensorProduct.lift (hochschildCoboundary R A (hochschildChains R A n) n (tprod R)) := (rfl)

/-- Evaluation of `TauCeti.hochschildBoundary` on a pure tensor. -/
@[simp]
theorem hochschildBoundary_tprod {n : ℕ} (a : Fin (n + 2) → A) :
    hochschildBoundary R A n (tprod R a) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • tprod R (hochschildFace i a) := by
  rw [hochschildBoundary_def, PiTensorProduct.lift.tprod, hochschildCoboundary_apply]

/-- The bar boundary `b'_n : C_{n+1}(A) → C_n(A)` (all faces except the last). -/
def barBoundary (n : ℕ) :
    hochschildChains R A (n + 1) →ₗ[R] hochschildChains R A n :=
  PiTensorProduct.lift (barCoboundary R A (hochschildChains R A n) n (tprod R))

/-- Explicit definition of `TauCeti.barBoundary`. -/
theorem barBoundary_def (n : ℕ) :
    barBoundary R A n =
      PiTensorProduct.lift (barCoboundary R A (hochschildChains R A n) n (tprod R)) := (rfl)

/-- Evaluation of `TauCeti.barBoundary` on a pure tensor. -/
@[simp]
theorem barBoundary_tprod {n : ℕ} (a : Fin (n + 2) → A) :
    barBoundary R A n (tprod R a) =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • tprod R (hochschildFace i.castSucc a) := by
  rw [barBoundary_def, PiTensorProduct.lift.tprod, barCoboundary_apply]
  simp [hochschildFace_castSucc]

/-- The bar contraction `s_n : C_n(A) → C_{n+1}(A)` inserting `1` in the zeroth slot. -/
def barChainContraction (n : ℕ) :
    hochschildChains R A n →ₗ[R] hochschildChains R A (n + 1) :=
  PiTensorProduct.lift (barContraction R A (hochschildChains R A (n + 1)) n (tprod R))

/-- Explicit definition of `TauCeti.barChainContraction`. -/
theorem barChainContraction_def (n : ℕ) :
    barChainContraction R A n =
      PiTensorProduct.lift (barContraction R A (hochschildChains R A (n + 1)) n (tprod R)) := (rfl)

/-- Evaluation of `TauCeti.barChainContraction` on a pure tensor. -/
@[simp]
theorem barChainContraction_tprod {n : ℕ} (a : Fin (n + 1) → A) :
    barChainContraction R A n (tprod R a) = tprod R (Fin.cons 1 a) := by
  rw [barChainContraction_def, PiTensorProduct.lift.tprod, barContraction_apply]

/-- Connes' boundary operator `B_n = (1 - t_{n+1}) ∘ s_n ∘ N_n : C_n(A) → C_{n+1}(A)`. -/
def connesChainB (n : ℕ) :
    hochschildChains R A n →ₗ[R] hochschildChains R A (n + 1) :=
  (1 - cyclicChainOperator R A (n + 1)) ∘ₗ barChainContraction R A n ∘ₗ cyclicChainNorm R A n

/-- Explicit definition of `TauCeti.connesChainB`. -/
theorem connesChainB_def (n : ℕ) :
    connesChainB R A n =
      (1 - cyclicChainOperator R A (n + 1)) ∘ₗ
        barChainContraction R A n ∘ₗ cyclicChainNorm R A n := (rfl)

section CompNaturality

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {n : ℕ}

private theorem compMultilinearMap_hochschildCoboundary (f : M →ₗ[R] N)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    f.compMultilinearMap (hochschildCoboundary R A M n φ) =
      hochschildCoboundary R A N n (f.compMultilinearMap φ) := by
  ext a; simp [hochschildCoboundary_apply, map_sum, map_zsmul]

private theorem compMultilinearMap_barCoboundary (f : M →ₗ[R] N)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    f.compMultilinearMap (barCoboundary R A M n φ) =
      barCoboundary R A N n (f.compMultilinearMap φ) := by
  ext a; simp [barCoboundary_apply, map_sum, map_zsmul]

private theorem compMultilinearMap_cyclicNorm (f : M →ₗ[R] N)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    f.compMultilinearMap (cyclicNorm R A M n φ) =
      cyclicNorm R A N n (f.compMultilinearMap φ) := by
  ext a; simp [cyclicNorm_apply, map_sum, map_zsmul]

private theorem compMultilinearMap_barContraction (f : M →ₗ[R] N)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ A) M) :
    f.compMultilinearMap (barContraction R A M n φ) =
      barContraction R A N n (f.compMultilinearMap φ) := by
  ext a; simp

private theorem compMultilinearMap_connesB (f : M →ₗ[R] N)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ A) M) :
    f.compMultilinearMap (connesB R A M n φ) =
      connesB R A N n (f.compMultilinearMap φ) := by
  rw [connesB_apply, connesB_apply, compMultilinearMap_cyclicNorm,
    compMultilinearMap_barContraction]
  congr 2; ext a; simp

end CompNaturality

/-- Connes' chain operator `B_n` is the transpose of the cochain operator `connesB`. -/
theorem connesChainB_eq_lift (n : ℕ) :
    connesChainB R A n =
      PiTensorProduct.lift (connesB R A (hochschildChains R A (n + 1)) n (tprod R)) := by
  apply PiTensorProduct.ext
  ext a
  rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
    PiTensorProduct.lift.tprod, connesChainB_def, LinearMap.comp_apply, LinearMap.comp_apply]
  have h1 : cyclicChainNorm R A n (tprod R a) =
      cyclicNorm R A (hochschildChains R A n) n (tprod R) a := by
    rw [cyclicChainNorm_eq_lift, PiTensorProduct.lift.tprod]
  rw [h1]
  have h2 :
      ((1 - cyclicChainOperator R A (n + 1)) ∘ₗ barChainContraction R A n).compMultilinearMap
        (cyclicNorm R A (hochschildChains R A n) n (tprod R)) =
      connesB R A (hochschildChains R A (n + 1)) n (tprod R) := by
    rw [compMultilinearMap_cyclicNorm, connesB_apply]
    congr 1
    ext b
    simp [LinearMap.sub_apply]
  exact MultilinearMap.congr_fun h2 a

/-- The Hochschild boundary squares to zero: `b_n ∘ b_{n+1} = 0`. -/
@[simp]
theorem hochschildBoundary_comp_hochschildBoundary (n : ℕ) :
    hochschildBoundary R A n ∘ₗ hochschildBoundary R A (n + 1) = 0 := by
  apply PiTensorProduct.ext
  ext a
  have h0 : (hochschildBoundary R A n ∘ₗ hochschildBoundary R A (n + 1)).compMultilinearMap
      (tprod R) =
      (hochschildBoundary R A n).compMultilinearMap
        (hochschildCoboundary R A _ (n + 1) (tprod R)) := by
    ext b
    simp [hochschildBoundary_def]
  rw [h0, compMultilinearMap_hochschildCoboundary]
  have h : (hochschildBoundary R A n).compMultilinearMap (tprod R) =
      hochschildCoboundary R A _ n (tprod R) := by
    ext b
    simp [hochschildBoundary_def]
  rw [h, hochschildCoboundary_hochschildCoboundary]
  rfl

/-- The bar boundary squares to zero: `b'_n ∘ b'_{n+1} = 0`. -/
@[simp]
theorem barBoundary_comp_barBoundary (n : ℕ) :
    barBoundary R A n ∘ₗ barBoundary R A (n + 1) = 0 := by
  apply PiTensorProduct.ext
  ext a
  have h0 : (barBoundary R A n ∘ₗ barBoundary R A (n + 1)).compMultilinearMap (tprod R) =
      (barBoundary R A n).compMultilinearMap (barCoboundary R A _ (n + 1) (tprod R)) := by
    ext b
    simp [barBoundary_def]
  rw [h0, compMultilinearMap_barCoboundary]
  have h : (barBoundary R A n).compMultilinearMap (tprod R) =
      barCoboundary R A _ n (tprod R) := by
    ext b
    simp [barBoundary_def]
  rw [h, barCoboundary_barCoboundary]
  rfl

/-- First cyclic bicomplex commutation relation on chains:
`b_n ∘ (1 - t_{n+1}) = (1 - t_n) ∘ b'_n`. -/
theorem hochschildBoundary_comp_one_sub_cyclicChainOperator (n : ℕ) :
    hochschildBoundary R A n ∘ₗ (1 - cyclicChainOperator R A (n + 1)) =
      (1 - cyclicChainOperator R A n) ∘ₗ barBoundary R A n := by
  apply PiTensorProduct.ext
  ext a
  have hL : (hochschildBoundary R A n ∘ₗ (1 - cyclicChainOperator R A (n + 1))).compMultilinearMap
      (tprod R) =
      (1 - cyclicOperator R A _ (n + 1)) (hochschildCoboundary R A _ n (tprod R)) := by
    ext b
    simp [LinearMap.sub_apply, hochschildCoboundary_apply, map_zsmul]
  have hR : ((1 - cyclicChainOperator R A n) ∘ₗ barBoundary R A n).compMultilinearMap (tprod R) =
      barCoboundary R A _ n ((1 - cyclicOperator R A _ n) (tprod R)) := by
    ext b
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      one_apply_eq_self, barBoundary_tprod, cyclicChainOperator_tprod, map_sum, map_zsmul,
      barCoboundary_apply, hochschildFace_castSucc, sub_apply, cyclicOperator_apply]
  have hco := LinearMap.congr_fun
    (one_sub_cyclicOperator_comp_hochschildCoboundary R A (hochschildChains R A n) n) (tprod R)
  exact (MultilinearMap.congr_fun hL a).trans
    ((MultilinearMap.congr_fun hco a).trans (MultilinearMap.congr_fun hR a).symm)

/-- Second cyclic bicomplex commutation relation on chains:
`N_n ∘ b_n = b'_n ∘ N_{n+1}`. -/
theorem cyclicChainNorm_comp_hochschildBoundary (n : ℕ) :
    cyclicChainNorm R A n ∘ₗ hochschildBoundary R A n =
      barBoundary R A n ∘ₗ cyclicChainNorm R A (n + 1) := by
  apply PiTensorProduct.ext
  ext a
  have hL : (cyclicChainNorm R A n ∘ₗ hochschildBoundary R A n).compMultilinearMap (tprod R) =
      hochschildCoboundary R A _ n (cyclicNorm R A _ n (tprod R)) := by
    have h1 : (cyclicChainNorm R A n ∘ₗ hochschildBoundary R A n).compMultilinearMap (tprod R) =
        (cyclicChainNorm R A n).compMultilinearMap (hochschildCoboundary R A _ n (tprod R)) := by
      ext b; simp [hochschildBoundary_def]
    rw [h1, compMultilinearMap_hochschildCoboundary]
    congr 1
    ext b
    rw [LinearMap.compMultilinearMap_apply, cyclicChainNorm_eq_lift, PiTensorProduct.lift.tprod]
  have hR : (barBoundary R A n ∘ₗ cyclicChainNorm R A (n + 1)).compMultilinearMap (tprod R) =
      cyclicNorm R A _ (n + 1) (barCoboundary R A _ n (tprod R)) := by
    have h1 : (barBoundary R A n ∘ₗ cyclicChainNorm R A (n + 1)).compMultilinearMap (tprod R) =
        (barBoundary R A n).compMultilinearMap (cyclicNorm R A _ (n + 1) (tprod R)) := by
      ext b
      rw [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, cyclicChainNorm_eq_lift,
        PiTensorProduct.lift.tprod]
      rfl
    rw [h1, compMultilinearMap_cyclicNorm]
    congr 1
    ext b
    simp [barBoundary_def]
  have hco := LinearMap.congr_fun
    (hochschildCoboundary_comp_cyclicNorm R A (hochschildChains R A n) n) (tprod R)
  exact (MultilinearMap.congr_fun hL a).trans
    ((MultilinearMap.congr_fun hco a).trans (MultilinearMap.congr_fun hR a).symm)

/-- Bar contracting homotopy in degree `0`: `b'_0 ∘ s_0 = 1`. -/
@[simp]
theorem barBoundary_comp_barChainContraction_zero :
    barBoundary R A 0 ∘ₗ barChainContraction R A 0 = 1 := by
  apply PiTensorProduct.ext
  ext a
  have h0 : (barBoundary R A 0 ∘ₗ barChainContraction R A 0).compMultilinearMap (tprod R) =
      (barBoundary R A 0).compMultilinearMap (barContraction R A _ 0 (tprod R)) := by
    ext b; simp [barChainContraction_def]
  rw [h0, compMultilinearMap_barContraction]
  have h : (barBoundary R A 0).compMultilinearMap (tprod R) = barCoboundary R A _ 0 (tprod R) := by
    ext b; simp [barBoundary_def]
  rw [h, barContraction_barCoboundary_zero]
  rfl

/-- Bar contracting homotopy in positive degrees: `s_n ∘ b'_n + b'_{n+1} ∘ s_{n+1} = 1`. -/
theorem barChainContraction_comp_barBoundary_add (n : ℕ) :
    barChainContraction R A n ∘ₗ barBoundary R A n +
      barBoundary R A (n + 1) ∘ₗ barChainContraction R A (n + 1) = 1 := by
  apply PiTensorProduct.ext
  ext a
  have h1 : (barChainContraction R A n ∘ₗ barBoundary R A n).compMultilinearMap (tprod R) =
      barCoboundary R A _ n (barContraction R A _ n (tprod R)) := by
    have h0 : (barChainContraction R A n ∘ₗ barBoundary R A n).compMultilinearMap (tprod R) =
        (barChainContraction R A n).compMultilinearMap (barCoboundary R A _ n (tprod R)) := by
      ext b; simp [barBoundary_def]
    rw [h0, compMultilinearMap_barCoboundary]
    congr 1
    ext b; simp [barChainContraction_def]
  have h2 : (barBoundary R A (n + 1) ∘ₗ barChainContraction R A (n + 1)).compMultilinearMap
      (tprod R) = barContraction R A _ (n + 1) (barCoboundary R A _ (n + 1) (tprod R)) := by
    have h0 : (barBoundary R A (n + 1) ∘ₗ barChainContraction R A (n + 1)).compMultilinearMap
        (tprod R) =
        (barBoundary R A (n + 1)).compMultilinearMap (barContraction R A _ (n + 1) (tprod R)) := by
      ext b; simp [barChainContraction_def]
    rw [h0, compMultilinearMap_barContraction]
    congr 1
    ext b; simp [barBoundary_def]
  have hco := barCoboundary_barContraction_add_barContraction_barCoboundary
    (R := R) (A := A) (M := hochschildChains R A (n + 1)) (n := n) (tprod R)
  rw [LinearMap.compMultilinearMap_apply, LinearMap.add_apply, LinearMap.compMultilinearMap_apply,
    one_apply_eq_self, ← LinearMap.compMultilinearMap_apply, ← LinearMap.compMultilinearMap_apply,
    h1, h2]
  exact MultilinearMap.congr_fun hco a

/-- Connes' chain operator `B_n` kills `im(1 - t_n)`: `B_n ∘ (1 - t_n) = 0`. -/
@[simp]
theorem connesChainB_comp_one_sub_cyclicChainOperator (n : ℕ) :
    connesChainB R A n ∘ₗ (1 - cyclicChainOperator R A n) = 0 := by
  rw [connesChainB_def, LinearMap.comp_assoc, LinearMap.comp_assoc]
  have h : cyclicChainNorm R A n ∘ₗ (1 - cyclicChainOperator R A n) = 0 :=
    cyclicChainNorm_mul_one_sub_cyclicChainOperator R A n
  rw [h, LinearMap.comp_zero, LinearMap.comp_zero]

/-- Connes' chain operator squares to zero: `B_{n+1} ∘ B_n = 0`. -/
@[simp]
theorem connesChainB_comp_connesChainB (n : ℕ) :
    connesChainB R A (n + 1) ∘ₗ connesChainB R A n = 0 := by
  rw [connesChainB_def R A n, ← LinearMap.comp_assoc,
    connesChainB_comp_one_sub_cyclicChainOperator, LinearMap.zero_comp]

/-- Bottom-degree mixed identity on chains: `b_0 ∘ B_0 = 0`. -/
@[simp]
theorem hochschildBoundary_comp_connesChainB_zero :
    hochschildBoundary R A 0 ∘ₗ connesChainB R A 0 = 0 := by
  rw [connesChainB_def, ← LinearMap.comp_assoc,
    hochschildBoundary_comp_one_sub_cyclicChainOperator, cyclicChainOperator_zero, sub_self,
    LinearMap.zero_comp, LinearMap.zero_comp]

/-- Mixed-complex anticommutation on chains: `B_n ∘ b_n + b_{n+1} ∘ B_{n+1} = 0`. -/
theorem connesChainB_comp_hochschildBoundary_add (n : ℕ) :
    connesChainB R A n ∘ₗ hochschildBoundary R A n +
      hochschildBoundary R A (n + 1) ∘ₗ connesChainB R A (n + 1) = 0 := by
  apply PiTensorProduct.ext
  ext a
  have h1 : (connesChainB R A n ∘ₗ hochschildBoundary R A n).compMultilinearMap (tprod R) =
      hochschildCoboundary R A _ n (connesB R A _ n (tprod R)) := by
    have h0 : (connesChainB R A n ∘ₗ hochschildBoundary R A n).compMultilinearMap (tprod R) =
        (connesChainB R A n).compMultilinearMap (hochschildCoboundary R A _ n (tprod R)) := by
      ext b; simp [hochschildBoundary_def]
    rw [h0, compMultilinearMap_hochschildCoboundary]
    congr 1
    ext b
    rw [LinearMap.compMultilinearMap_apply, connesChainB_eq_lift, PiTensorProduct.lift.tprod]
  have h2 : (hochschildBoundary R A (n + 1) ∘ₗ connesChainB R A (n + 1)).compMultilinearMap
      (tprod R) = connesB R A _ (n + 1) (hochschildCoboundary R A _ (n + 1) (tprod R)) := by
    have h0 : (hochschildBoundary R A (n + 1) ∘ₗ connesChainB R A (n + 1)).compMultilinearMap
        (tprod R) =
        (hochschildBoundary R A (n + 1)).compMultilinearMap (connesB R A _ (n + 1) (tprod R)) := by
      ext b
      rw [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, connesChainB_eq_lift,
        PiTensorProduct.lift.tprod]
      rfl
    rw [h0, compMultilinearMap_connesB]
    congr 1
    ext b; simp [hochschildBoundary_def]
  have hco := hochschildCoboundary_connesB_add_connesB_hochschildCoboundary
    (R := R) (A := A) (M := hochschildChains R A (n + 1)) (n := n) (tprod R)
  rw [LinearMap.compMultilinearMap_apply, LinearMap.add_apply, LinearMap.compMultilinearMap_apply,
    LinearMap.zero_apply, ← LinearMap.compMultilinearMap_apply,
    ← LinearMap.compMultilinearMap_apply, h1, h2]
  exact MultilinearMap.congr_fun hco a

/-- Chain-level key cycle identity: if `(1 - t_{n+1}) u` is a Hochschild cycle and `n + 1` is
invertible in `R`, then `x := ⅟(n + 1) • b'_n u` satisfies `N_n x = b'_n u` and
`(1 - t_{n+1}) u - B_n x = b_{n+1} ((1 - t_{n+2}) (s_{n+1} u))`. -/
theorem connesChainB_sub_eq_hochschildBoundary_of_apply_one_sub {n : ℕ}
    [Invertible (n + 1 : R)] (u : hochschildChains R A (n + 1))
    (hu : hochschildBoundary R A n ((1 - cyclicChainOperator R A (n + 1)) u) = 0) :
    cyclicChainNorm R A n (⅟(n + 1 : R) • barBoundary R A n u) = barBoundary R A n u ∧
      (1 - cyclicChainOperator R A (n + 1)) u -
          connesChainB R A n (⅟(n + 1 : R) • barBoundary R A n u) =
        hochschildBoundary R A (n + 1)
          ((1 - cyclicChainOperator R A (n + 2)) (barChainContraction R A (n + 1) u)) := by
  have hfix : (1 - cyclicChainOperator R A n) (barBoundary R A n u) = 0 := by
    have hcomm := LinearMap.congr_fun (hochschildBoundary_comp_one_sub_cyclicChainOperator R A n) u
    exact hcomm.symm.trans hu
  have hN : cyclicChainNorm R A n (barBoundary R A n u) = (n + 1 : R) • barBoundary R A n u := by
    have hsplit := LinearMap.congr_fun
      (unnormalizedCyclicChainRowHomotopy_mul_one_sub_cyclicChainOperator R A n)
      (barBoundary R A n u)
    rw [mul_apply_eq_comp, hfix, map_zero, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self] at hsplit
    exact (sub_eq_zero.mp hsplit.symm).symm
  have hNx : cyclicChainNorm R A n (⅟(n + 1 : R) • barBoundary R A n u) = barBoundary R A n u := by
    rw [map_smul, hN, smul_smul, invOf_mul_self, one_smul]
  refine ⟨hNx, ?_⟩
  have hbar := LinearMap.congr_fun (barChainContraction_comp_barBoundary_add R A n) u
  simp only [LinearMap.add_apply, LinearMap.comp_apply, one_apply_eq_self] at hbar
  have hB : connesChainB R A n (⅟(n + 1 : R) • barBoundary R A n u) =
      (1 - cyclicChainOperator R A (n + 1)) (barChainContraction R A n (barBoundary R A n u)) := by
    rw [connesChainB_def, LinearMap.comp_apply, LinearMap.comp_apply, hNx]
  have hsub : u - barChainContraction R A n (barBoundary R A n u) =
      barBoundary R A (n + 1) (barChainContraction R A (n + 1) u) :=
    (eq_sub_of_add_eq' hbar).symm
  rw [hB, ← map_sub, hsub]
  exact (LinearMap.congr_fun
    (hochschildBoundary_comp_one_sub_cyclicChainOperator R A (n + 1))
    (barChainContraction R A (n + 1) u)).symm

end RingOps

end ChainOperators

/-! ### Hochschild homology, cyclic homology, and the maps `I` and `B` -/

section Homology

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- The submodule of Hochschild `n`-cycles in `C_n(A)`. -/
def hochschildCycles : ∀ n : ℕ, Submodule R (hochschildChains R A n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (hochschildBoundary R A n)

/-- Every `0`-chain is a Hochschild `0`-cycle. -/
@[simp]
theorem hochschildCycles_zero : hochschildCycles R A 0 = ⊤ := (rfl)

/-- The Hochschild `(n + 1)`-cycles are the kernel of `b_n`. -/
@[simp]
theorem hochschildCycles_succ (n : ℕ) :
    hochschildCycles R A (n + 1) = LinearMap.ker (hochschildBoundary R A n) := (rfl)

/-- Every Hochschild boundary `b_n x` is a Hochschild `n`-cycle. -/
theorem hochschildBoundary_mem_hochschildCycles (n : ℕ) (x : hochschildChains R A (n + 1)) :
    hochschildBoundary R A n x ∈ hochschildCycles R A n := by
  cases n with
  | zero => rw [hochschildCycles_zero]; trivial
  | succ m =>
    rw [hochschildCycles_succ, LinearMap.mem_ker]
    exact LinearMap.congr_fun (hochschildBoundary_comp_hochschildBoundary R A m) x

/-- The submodule of Hochschild `n`-boundaries inside `hochschildCycles R A n`. -/
def hochschildBoundaries (n : ℕ) : Submodule R (hochschildCycles R A n) :=
  (LinearMap.range (hochschildBoundary R A n)).comap (hochschildCycles R A n).subtype

/-- Membership in `TauCeti.hochschildBoundaries`. -/
@[grind =]
theorem mem_hochschildBoundaries_iff {n : ℕ} (z : hochschildCycles R A n) :
    z ∈ hochschildBoundaries R A n ↔ ∃ y, hochschildBoundary R A n y = z.1 :=
  (Iff.rfl)

/-- The `n`-th Hochschild homology `HH_n(A)` of an `R`-algebra `A`. -/
abbrev hochschildHomology (n : ℕ) :=
  hochschildCycles R A n ⧸ hochschildBoundaries R A n

namespace hochschildHomology

variable {R A}

/-- The Hochschild homology class of a cycle `z`. -/
def mk {n : ℕ} (z : hochschildCycles R A n) : hochschildHomology R A n :=
  Submodule.Quotient.mk z

variable (R A) in
/-- The quotient linear map `Z_n(A) →ₗ[R] HH_n(A)`. -/
def mkLinearMap (n : ℕ) :
    hochschildCycles R A n →ₗ[R] hochschildHomology R A n :=
  (hochschildBoundaries R A n).mkQ

/-- Explicit quotient formula for `hochschildHomology.mk`. -/
theorem mk_def {n : ℕ} (z : hochschildCycles R A n) :
    mk z = Submodule.Quotient.mk z := (rfl)

/-- Evaluation of `hochschildHomology.mkLinearMap`. -/
@[simp]
theorem mkLinearMap_apply {n : ℕ} (z : hochschildCycles R A n) :
    mkLinearMap R A n z = mk z := (rfl)

/-- Surjectivity of the quotient map `hochschildHomology.mk`. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk (R := R) (A := A) (n := n)) :=
  Submodule.Quotient.mk_surjective _

/-- Addition of Hochschild homology classes. -/
@[simp]
theorem mk_add {n : ℕ} (z₁ z₂ : hochschildCycles R A n) :
    mk (z₁ + z₂) = mk z₁ + mk z₂ := (rfl)

/-- Subtraction of Hochschild homology classes. -/
@[simp]
theorem mk_sub {n : ℕ} (z₁ z₂ : hochschildCycles R A n) :
    mk (z₁ - z₂) = mk z₁ - mk z₂ := (rfl)

/-- Scalar multiplication of a Hochschild homology class. -/
@[simp]
theorem mk_smul {n : ℕ} (r : R) (z : hochschildCycles R A n) :
    mk (r • z) = r • mk z := (rfl)

/-- A Hochschild cycle represents `0` in `HH_n(A)` iff it lies in `im(b_n)`. -/
@[grind =]
theorem mk_eq_zero_iff {n : ℕ} (z : hochschildCycles R A n) :
    mk z = 0 ↔ ∃ y, hochschildBoundary R A n y = z.1 := by
  change (Submodule.Quotient.mk z : hochschildHomology R A n) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, mem_hochschildBoundaries_iff]

/-- Universal property of `hochschildHomology`: descend a linear map on cycles that kills
boundaries. -/
def desc {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (f : hochschildCycles R A n →ₗ[R] M)
    (hf : ∀ y, f ⟨hochschildBoundary R A n y,
      hochschildBoundary_mem_hochschildCycles R A n y⟩ = 0) :
    hochschildHomology R A n →ₗ[R] M :=
  (hochschildBoundaries R A n).liftQ f fun z hz ↦ by
    rcases (mem_hochschildBoundaries_iff R A z).1 hz with ⟨y, hy⟩
    have hzy : z = ⟨hochschildBoundary R A n y,
        hochschildBoundary_mem_hochschildCycles R A n y⟩ :=
      Subtype.ext hy.symm
    rw [LinearMap.mem_ker, hzy]
    exact hf y

/-- Evaluation of `hochschildHomology.desc` on a homology class. -/
@[simp]
theorem desc_mk {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (f : hochschildCycles R A n →ₗ[R] M)
    (hf : ∀ y, f ⟨hochschildBoundary R A n y,
      hochschildBoundary_mem_hochschildCycles R A n y⟩ = 0)
    (z : hochschildCycles R A n) :
    desc f hf (mk z) = f z :=
  (rfl)

end hochschildHomology

/-- The cyclic relation submodule `im(1 - t_n) ⊆ C_n(A)`. -/
def cyclicRelSubmodule (n : ℕ) : Submodule R (hochschildChains R A n) :=
  LinearMap.range (1 - cyclicChainOperator R A n)

/-- Explicit definition of `TauCeti.cyclicRelSubmodule`. -/
theorem cyclicRelSubmodule_def (n : ℕ) :
    cyclicRelSubmodule R A n = LinearMap.range (1 - cyclicChainOperator R A n) :=
  (rfl)

/-- Membership in `TauCeti.cyclicRelSubmodule`. -/
theorem mem_cyclicRelSubmodule_iff {n : ℕ} {x : hochschildChains R A n} :
    x ∈ cyclicRelSubmodule R A n ↔ ∃ u, (1 - cyclicChainOperator R A n) u = x :=
  (Iff.rfl)

/-- The cyclic relation submodule in degree `0` is trivial. -/
@[simp]
theorem cyclicRelSubmodule_zero : cyclicRelSubmodule R A 0 = ⊥ := by
  simp [cyclicRelSubmodule_def]

/-- Connes' degree-`n` cyclic chain module `C^λ_n(A) = C_n(A) / im(1 - t_n)`. -/
abbrev cyclicChains (n : ℕ) :=
  hochschildChains R A n ⧸ cyclicRelSubmodule R A n

/-- The cyclic boundary `b^λ_n : C^λ_{n+1}(A) → C^λ_n(A)` descended from `b_n`. -/
def cyclicBoundary (n : ℕ) : cyclicChains R A (n + 1) →ₗ[R] cyclicChains R A n :=
  (cyclicRelSubmodule R A (n + 1)).liftQ
    ((cyclicRelSubmodule R A n).mkQ ∘ₗ hochschildBoundary R A n) <| by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have h := LinearMap.congr_fun (hochschildBoundary_comp_one_sub_cyclicChainOperator R A n) u
    exact (mem_cyclicRelSubmodule_iff R A).2 ⟨barBoundary R A n u, h.symm⟩

/-- Evaluation of `TauCeti.cyclicBoundary` on a quotient class. -/
@[simp]
theorem cyclicBoundary_mk (n : ℕ) (x : hochschildChains R A (n + 1)) :
    cyclicBoundary R A n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (hochschildBoundary R A n x) :=
  (rfl)

/-- The cyclic boundary squares to zero: `b^λ_n ∘ b^λ_{n+1} = 0`. -/
@[simp]
theorem cyclicBoundary_comp_cyclicBoundary (n : ℕ) :
    cyclicBoundary R A n ∘ₗ cyclicBoundary R A (n + 1) = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearMap.comp_apply, cyclicBoundary_mk, LinearMap.zero_apply]
  have h := LinearMap.congr_fun (hochschildBoundary_comp_hochschildBoundary R A n) y
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h
  rw [h, Submodule.Quotient.mk_zero]

/-- The submodule of cyclic `n`-cycles in `C^λ_n(A)`. -/
def cyclicCycles : ∀ n : ℕ, Submodule R (cyclicChains R A n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (cyclicBoundary R A n)

/-- Every `0`-chain in `C^λ_0(A)` is a cyclic `0`-cycle. -/
@[simp]
theorem cyclicCycles_zero : cyclicCycles R A 0 = ⊤ := (rfl)

/-- The cyclic `(n + 1)`-cycles are the kernel of `b^λ_n`. -/
@[simp]
theorem cyclicCycles_succ (n : ℕ) :
    cyclicCycles R A (n + 1) = LinearMap.ker (cyclicBoundary R A n) := (rfl)

/-- Every cyclic boundary `b^λ_n x` is a cyclic `n`-cycle. -/
theorem cyclicBoundary_mem_cyclicCycles (n : ℕ) (x : cyclicChains R A (n + 1)) :
    cyclicBoundary R A n x ∈ cyclicCycles R A n := by
  cases n with
  | zero => rw [cyclicCycles_zero]; trivial
  | succ m =>
    rw [cyclicCycles_succ, LinearMap.mem_ker]
    exact LinearMap.congr_fun (cyclicBoundary_comp_cyclicBoundary R A m) x

/-- The submodule of cyclic `n`-boundaries inside `cyclicCycles R A n`. -/
def cyclicBoundaries (n : ℕ) : Submodule R (cyclicCycles R A n) :=
  (LinearMap.range (cyclicBoundary R A n)).comap (cyclicCycles R A n).subtype

/-- Membership in `TauCeti.cyclicBoundaries`. -/
@[grind =]
theorem mem_cyclicBoundaries_iff {n : ℕ} (z : cyclicCycles R A n) :
    z ∈ cyclicBoundaries R A n ↔ ∃ y, cyclicBoundary R A n y = z.1 :=
  (Iff.rfl)

/-- The `n`-th cyclic homology `HC_n(A)` of an `R`-algebra `A`. -/
abbrev cyclicHomology (n : ℕ) :=
  cyclicCycles R A n ⧸ cyclicBoundaries R A n

namespace cyclicHomology

variable {R A}

/-- The cyclic homology class of a cyclic cycle `z`. -/
def mk {n : ℕ} (z : cyclicCycles R A n) : cyclicHomology R A n :=
  Submodule.Quotient.mk z

variable (R A) in
/-- The quotient linear map `Z^λ_n(A) →ₗ[R] HC_n(A)`. -/
def mkLinearMap (n : ℕ) :
    cyclicCycles R A n →ₗ[R] cyclicHomology R A n :=
  (cyclicBoundaries R A n).mkQ

/-- Explicit quotient formula for `cyclicHomology.mk`. -/
theorem mk_def {n : ℕ} (z : cyclicCycles R A n) :
    mk z = Submodule.Quotient.mk z := (rfl)

/-- Evaluation of `cyclicHomology.mkLinearMap`. -/
@[simp]
theorem mkLinearMap_apply {n : ℕ} (z : cyclicCycles R A n) :
    mkLinearMap R A n z = mk z := (rfl)

/-- Surjectivity of `cyclicHomology.mk`. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk (R := R) (A := A) (n := n)) :=
  Submodule.Quotient.mk_surjective _

/-- Addition of cyclic homology classes. -/
@[simp]
theorem mk_add {n : ℕ} (z₁ z₂ : cyclicCycles R A n) :
    mk (z₁ + z₂) = mk z₁ + mk z₂ := (rfl)

/-- Subtraction of cyclic homology classes. -/
@[simp]
theorem mk_sub {n : ℕ} (z₁ z₂ : cyclicCycles R A n) :
    mk (z₁ - z₂) = mk z₁ - mk z₂ := (rfl)

/-- Scalar multiplication of a cyclic homology class. -/
@[simp]
theorem mk_smul {n : ℕ} (r : R) (z : cyclicCycles R A n) :
    mk (r • z) = r • mk z := (rfl)

/-- A cyclic cycle represents `0` in `HC_n(A)` iff it lies in `im(b^λ_n)`. -/
@[grind =]
theorem mk_eq_zero_iff {n : ℕ} (z : cyclicCycles R A n) :
    mk z = 0 ↔ ∃ y, cyclicBoundary R A n y = z.1 := by
  change (Submodule.Quotient.mk z : cyclicHomology R A n) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, mem_cyclicBoundaries_iff]

/-- Universal property of `cyclicHomology`: descend a linear map on cyclic cycles that kills
cyclic boundaries. -/
def desc {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (f : cyclicCycles R A n →ₗ[R] M)
    (hf : ∀ y, f ⟨cyclicBoundary R A n y, cyclicBoundary_mem_cyclicCycles R A n y⟩ = 0) :
    cyclicHomology R A n →ₗ[R] M :=
  (cyclicBoundaries R A n).liftQ f fun z hz ↦ by
    rcases (mem_cyclicBoundaries_iff R A z).1 hz with ⟨y, hy⟩
    have hzy : z = ⟨cyclicBoundary R A n y, cyclicBoundary_mem_cyclicCycles R A n y⟩ :=
      Subtype.ext hy.symm
    rw [LinearMap.mem_ker, hzy]
    exact hf y

/-- Evaluation of `cyclicHomology.desc` on a homology class. -/
@[simp]
theorem desc_mk {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (f : cyclicCycles R A n →ₗ[R] M)
    (hf : ∀ y, f ⟨cyclicBoundary R A n y, cyclicBoundary_mem_cyclicCycles R A n y⟩ = 0)
    (z : cyclicCycles R A n) :
    desc f hf (mk z) = f z :=
  (rfl)

end cyclicHomology

/-- A Hochschild `n`-cycle projects to a cyclic `n`-cycle in `C^λ_n(A)`. -/
theorem mk_mem_cyclicCycles_of_mem_hochschildCycles {n : ℕ} {x : hochschildChains R A n}
    (hx : x ∈ hochschildCycles R A n) :
    (Submodule.Quotient.mk x : cyclicChains R A n) ∈ cyclicCycles R A n := by
  cases n with
  | zero => rw [cyclicCycles_zero]; trivial
  | succ m =>
    rw [cyclicCycles_succ, LinearMap.mem_ker, cyclicBoundary_mk]
    rw [hochschildCycles_succ, LinearMap.mem_ker] at hx
    rw [hx, Submodule.Quotient.mk_zero]

/-- Connes' natural comparison map `I_n : HH_n(A) → HC_n(A)`. -/
def hochschildHomology.toCyclic (n : ℕ) :
    hochschildHomology R A n →ₗ[R] cyclicHomology R A n :=
  hochschildHomology.desc
    { toFun z := cyclicHomology.mk
        ⟨Submodule.Quotient.mk z.1, mk_mem_cyclicCycles_of_mem_hochschildCycles R A z.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    fun y ↦ (cyclicHomology.mk_eq_zero_iff _).2 ⟨Submodule.Quotient.mk y, rfl⟩

/-- Evaluation of `I_n` on a Hochschild homology class. -/
@[simp]
theorem hochschildHomology.toCyclic_mk {n : ℕ} (z : hochschildCycles R A n) :
    hochschildHomology.toCyclic R A n (hochschildHomology.mk z) =
      cyclicHomology.mk
        ⟨Submodule.Quotient.mk z.1, mk_mem_cyclicCycles_of_mem_hochschildCycles R A z.2⟩ :=
  (rfl)

/-- `I_1 : HH_1(A) → HC_1(A)` is surjective over every commutative ring `R`. -/
theorem hochschildHomology.toCyclic_one_surjective :
    Function.Surjective (hochschildHomology.toCyclic R A 1) := by
  intro c
  obtain ⟨⟨q, hq⟩, rfl⟩ := cyclicHomology.mk_surjective 1 c
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hx : x ∈ hochschildCycles R A 1 := by
    rw [cyclicCycles_succ, LinearMap.mem_ker, cyclicBoundary_mk, Submodule.Quotient.mk_eq_zero,
      cyclicRelSubmodule_zero, Submodule.mem_bot] at hq
    exact hq
  exact ⟨hochschildHomology.mk ⟨x, hx⟩, rfl⟩

/-- The chain operator `B_n` descends to `C^λ_n(A) → C_{n+1}(A)` since `B_n ∘ (1 - t_n) = 0`. -/
def cyclicChainConnesB (n : ℕ) :
    cyclicChains R A n →ₗ[R] hochschildChains R A (n + 1) :=
  (cyclicRelSubmodule R A n).liftQ (connesChainB R A n) fun _ ⟨u, hu⟩ ↦ by
    rw [LinearMap.mem_ker, ← hu]
    exact LinearMap.congr_fun (connesChainB_comp_one_sub_cyclicChainOperator R A n) u

/-- Evaluation of `TauCeti.cyclicChainConnesB` on a quotient class. -/
@[simp]
theorem cyclicChainConnesB_mk (n : ℕ) (x : hochschildChains R A n) :
    cyclicChainConnesB R A n (Submodule.Quotient.mk x) = connesChainB R A n x :=
  (rfl)

/-- `cyclicChainConnesB` maps cyclic `n`-cycles to Hochschild `(n + 1)`-cycles. -/
theorem cyclicChainConnesB_mem_hochschildCycles (n : ℕ) (z : cyclicCycles R A n) :
    cyclicChainConnesB R A n z.1 ∈ hochschildCycles R A (n + 1) := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (cyclicRelSubmodule R A n) z.1
  rw [← hx, cyclicChainConnesB_mk, hochschildCycles_succ, LinearMap.mem_ker]
  cases n with
  | zero =>
    exact LinearMap.congr_fun (hochschildBoundary_comp_connesChainB_zero R A) x
  | succ m =>
    have hcycle : cyclicBoundary R A m (Submodule.Quotient.mk x) = 0 := by
      have hz : z.1 ∈ LinearMap.ker (cyclicBoundary R A m) := z.2
      rw [LinearMap.mem_ker, ← hx] at hz
      exact hz
    rw [cyclicBoundary_mk, Submodule.Quotient.mk_eq_zero] at hcycle
    obtain ⟨u, hu⟩ := (mem_cyclicRelSubmodule_iff R A).1 hcycle
    have hanti := LinearMap.congr_fun (connesChainB_comp_hochschildBoundary_add R A m) x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hanti
    have hkill : connesChainB R A m (hochschildBoundary R A m x) = 0 := by
      rw [← hu]
      exact LinearMap.congr_fun (connesChainB_comp_one_sub_cyclicChainOperator R A m) u
    rw [hkill, zero_add] at hanti
    exact hanti

/-- Connes' boundary map `B_n : HC_n(A) → HH_{n+1}(A)` on homology. -/
def cyclicHomology.connesB (n : ℕ) :
    cyclicHomology R A n →ₗ[R] hochschildHomology R A (n + 1) :=
  cyclicHomology.desc
    (hochschildHomology.mkLinearMap R A (n + 1) ∘ₗ
      (cyclicChainConnesB R A n ∘ₗ (cyclicCycles R A n).subtype).codRestrict
        (hochschildCycles R A (n + 1)) (cyclicChainConnesB_mem_hochschildCycles R A n))
    fun y ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (cyclicRelSubmodule R A (n + 1)) y
      change hochschildHomology.mk ⟨_, _⟩ = 0
      rw [hochschildHomology.mk_eq_zero_iff]
      refine ⟨-connesChainB R A (n + 1) x, ?_⟩
      have hanti := LinearMap.congr_fun (connesChainB_comp_hochschildBoundary_add R A n) x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hanti
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left hanti).symm

/-- Evaluation of `B_n : HC_n(A) → HH_{n+1}(A)` on a cyclic homology class. -/
@[simp]
theorem cyclicHomology.connesB_mk {n : ℕ} (z : cyclicCycles R A n) :
    cyclicHomology.connesB R A n (cyclicHomology.mk z) =
      hochschildHomology.mk
        ⟨cyclicChainConnesB R A n z.1, cyclicChainConnesB_mem_hochschildCycles R A n z⟩ :=
  (rfl)

/-- Exactness composition `I_{n+1} ∘ B_n = 0` over every commutative ring `R`. -/
@[simp]
theorem hochschildHomology.toCyclic_comp_connesB (n : ℕ) :
    hochschildHomology.toCyclic R A (n + 1) ∘ₗ cyclicHomology.connesB R A n = 0 := by
  apply LinearMap.ext
  intro c
  obtain ⟨⟨q, hq⟩, rfl⟩ := cyclicHomology.mk_surjective n c
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (cyclicRelSubmodule R A n) q
  simp only [LinearMap.comp_apply, cyclicHomology.connesB_mk, hochschildHomology.toCyclic_mk,
    LinearMap.zero_apply, cyclicHomology.mk_eq_zero_iff]
  refine ⟨0, ?_⟩
  rw [map_zero, cyclicChainConnesB_mk, connesChainB_def, LinearMap.comp_apply,
    LinearMap.comp_apply]
  exact ((Submodule.Quotient.mk_eq_zero _).2
    ((mem_cyclicRelSubmodule_iff R A).2 ⟨_, rfl⟩)).symm

end Homology

end TauCeti
