/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.QuantumPlane.Automorphism
public import Mathlib.Algebra.Lie.OfAssociative
public import TauCeti.Algebra.Lie.Derivation.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Derivation Lie Algebra of the Quantum Plane (Alev–Chamarie Decomposition)

This module constructs the canonical outer derivations of the quantum plane
`TauCeti.QuantumPlane q` (`R⟨x, y⟩ / (x y - q y x)`) and proves the Alev–Chamarie decomposition
of `TauCeti.derivationLieAlgebra K (QuantumPlane q)`:

1. **Generator extensionality, Euler derivations, and central-Euler derivations**: `derivation_ext`,
   the degree derivations `eulerX` and `eulerY`, and the `R`-linear embeddings `centerEulerX` and
   `centerEulerY` of `Subalgebra.center R (QuantumPlane q)`.
2. **Inner derivations and automorphism conjugation**: monomial coefficient formulas for
   `TauCeti.innerDerivation R w` on `x q` and `y q`, equivariance of inner derivations under
   algebra isomorphisms, and conjugation of `eulerX`, `eulerY`, `centerEulerX`, and `centerEulerY`
   by `diagAlgEquiv`.
3. **Alev–Chamarie derivation decomposition**: for `q ≠ 0` and `q ≠ 1` over a field `K`, every
   `K`-derivation decomposes as `TauCeti.innerDerivation K w + centerEulerX K q z₁ +
   centerEulerY K q z₂` (`derivation_eq_inner_add_centerEuler`), with direct-sum uniqueness over
   any integral domain (`inner_add_centerEuler_eq_zero_iff`, `inner_add_centerEuler_eq_iff`),
   non-root-of-unity specialization (`derivation_eq_inner_add_smul_euler_of_not_isRootOfUnity`),
   and rational witnesses at `q = 2` and `q = -1`.

## Main declarations

* `TauCeti.QuantumPlane.derivation_ext`, `TauCeti.QuantumPlane.eulerX`,
  `TauCeti.QuantumPlane.eulerY`, `TauCeti.QuantumPlane.centerEulerX`,
  `TauCeti.QuantumPlane.centerEulerY`: extensionality, Euler derivations, and central-Euler maps.
* `TauCeti.QuantumPlane.derivationLieAlgebraCongr_diagAlgEquiv_eulerX`,
  `TauCeti.QuantumPlane.derivationLieAlgebraCongr_diagAlgEquiv_eulerY`,
  `TauCeti.QuantumPlane.derivationLieAlgebraCongr_diagAlgEquiv_centerEulerX`,
  `TauCeti.QuantumPlane.derivationLieAlgebraCongr_diagAlgEquiv_centerEulerY`: conjugation API.
* `TauCeti.QuantumPlane.derivation_eq_inner_add_centerEuler`,
  `TauCeti.QuantumPlane.inner_add_centerEuler_eq_zero_iff`,
  `TauCeti.QuantumPlane.inner_add_centerEuler_eq_iff`,
  `TauCeti.QuantumPlane.derivation_eq_inner_add_smul_euler_of_not_isRootOfUnity`: Alev–Chamarie
  decomposition and uniqueness.
-/

public section

noncomputable section

namespace TauCeti.QuantumPlane

/-! ### 1. Generator extensionality, Euler derivations, and central-Euler derivations -/

section Euler

variable {R : Type*} [CommRing R]

private lemma derivation_apply_pow_eq {q : R}
    {D E : TauCeti.derivationLieAlgebra R (QuantumPlane q)} {a : QuantumPlane q}
    (ha : (D : Module.End R (QuantumPlane q)) a = (E : Module.End R (QuantumPlane q)) a) :
    ∀ n : ℕ, (D : Module.End R (QuantumPlane q)) (a ^ n) =
      (E : Module.End R (QuantumPlane q)) (a ^ n)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, TauCeti.derivationLieAlgebra.leibniz, TauCeti.derivationLieAlgebra.leibniz,
      derivation_apply_pow_eq ha n, ha]

/-- Two `R`-derivations of `TauCeti.QuantumPlane q` are equal whenever they agree on `x q` and
`y q`. -/
theorem derivation_ext {q : R} {D E : TauCeti.derivationLieAlgebra R (QuantumPlane q)}
    (hx : (D : Module.End R (QuantumPlane q)) (x q) = (E : Module.End R (QuantumPlane q)) (x q))
    (hy : (D : Module.End R (QuantumPlane q)) (y q) = (E : Module.End R (QuantumPlane q)) (y q)) :
    D = E := by
  apply Subtype.ext
  refine (basis q).ext fun ⟨j, k⟩ ↦ ?_
  rw [basis_apply, TauCeti.derivationLieAlgebra.leibniz, TauCeti.derivationLieAlgebra.leibniz,
    derivation_apply_pow_eq hy j, derivation_apply_pow_eq hx k]

private def weightDerivation (q : R) (wt : ℕ × ℕ → R)
    (hwt : ∀ j k a b, wt (j + a, k + b) = wt (j, k) + wt (a, b)) :
    TauCeti.derivationLieAlgebra R (QuantumPlane q) :=
  let f : Module.End R (QuantumPlane q) := (basis q).constr R fun p ↦ wt p • basis q p
  have hf_basis : ∀ p, f (basis q p) = wt p • basis q p := (basis q).constr_basis R _
  have hf_mul : ∀ j k a b, f (basis q (j, k) * basis q (a, b)) =
      f (basis q (j, k)) * basis q (a, b) + basis q (j, k) * f (basis q (a, b)) := fun j k a b ↦ by
    rw [basis_mul_basis, map_smul, hf_basis, hf_basis, hf_basis, smul_mul_assoc, mul_smul_comm,
      basis_mul_basis, smul_smul, smul_smul, smul_smul, ← add_smul, hwt]
    congr 1; ring
  ⟨f, TauCeti.mem_derivationLieAlgebra.mpr fun u v ↦ by
    rw [eq_sum_basis q u, Finset.sum_mul, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨j, k⟩ _ ↦ ?_
    rw [eq_sum_basis q v, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
    rw [smul_mul_smul_comm, map_smul, hf_mul j k a b, map_smul, map_smul, smul_add,
      smul_mul_smul_comm, smul_mul_smul_comm]⟩

private lemma coeff_diag_end {q : R} (f : Module.End R (QuantumPlane q)) (wt : ℕ × ℕ → R)
    (hf : ∀ p, f (basis q p) = wt p • basis q p) (w : QuantumPlane q) (p : ℕ × ℕ) :
    coeff q (f w) p = wt p * coeff q w p := by
  classical
  conv_lhs => rw [eq_sum_basis q w]
  rw [map_sum, coeff_sum]
  have hterm : ∀ r : ℕ × ℕ,
      coeff q (f (coeff q w r • basis q r)) p = if r = p then wt p * coeff q w r else 0 := by
    intro r
    rw [map_smul, hf, smul_smul, coeff_smul, coeff_basis]
    split_ifs with hr
    · subst hr; ring
    · ring
  simp_rw [hterm, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [coeff_def, Finsupp.notMem_support_iff.mp h, mul_zero]

/-- The `x`-degree Euler derivation of `TauCeti.QuantumPlane q` (`y^j x^k ↦ k • y^j x^k`). -/
def eulerX (q : R) : TauCeti.derivationLieAlgebra R (QuantumPlane q) :=
  weightDerivation q (fun p ↦ (p.2 : R)) fun _ _ _ _ ↦ by push_cast; rfl

/-- The `y`-degree Euler derivation of `TauCeti.QuantumPlane q` (`y^j x^k ↦ j • y^j x^k`). -/
def eulerY (q : R) : TauCeti.derivationLieAlgebra R (QuantumPlane q) :=
  weightDerivation q (fun p ↦ (p.1 : R)) fun _ _ _ _ ↦ by push_cast; rfl

@[simp]
theorem eulerX_basis (q : R) (j k : ℕ) :
    (eulerX q : Module.End R (QuantumPlane q)) (basis q (j, k)) = (k : R) • basis q (j, k) :=
  (basis q).constr_basis R _ (j, k)

@[simp]
theorem eulerX_x (q : R) : (eulerX q : Module.End R (QuantumPlane q)) (x q) = x q := by
  rw [x_eq_basis, eulerX_basis, Nat.cast_one, one_smul]

@[simp]
theorem eulerX_y (q : R) : (eulerX q : Module.End R (QuantumPlane q)) (y q) = 0 := by
  rw [y_eq_basis, eulerX_basis, Nat.cast_zero, zero_smul]

/-- `eulerX q` vanishes on `1`. -/
theorem eulerX_one (q : R) : (eulerX q : Module.End R (QuantumPlane q)) 1 = 0 :=
  TauCeti.derivationLieAlgebra.apply_one_eq_zero (eulerX q)

@[simp]
theorem coeff_eulerX (q : R) (w : QuantumPlane q) (j k : ℕ) :
    coeff q ((eulerX q : Module.End R (QuantumPlane q)) w) (j, k) =
      (k : R) * coeff q w (j, k) :=
  coeff_diag_end _ (fun p ↦ (p.2 : R)) (fun ⟨a, b⟩ ↦ eulerX_basis q a b) w (j, k)

@[simp]
theorem eulerY_basis (q : R) (j k : ℕ) :
    (eulerY q : Module.End R (QuantumPlane q)) (basis q (j, k)) = (j : R) • basis q (j, k) :=
  (basis q).constr_basis R _ (j, k)

@[simp]
theorem eulerY_x (q : R) : (eulerY q : Module.End R (QuantumPlane q)) (x q) = 0 := by
  rw [x_eq_basis, eulerY_basis, Nat.cast_zero, zero_smul]

@[simp]
theorem eulerY_y (q : R) : (eulerY q : Module.End R (QuantumPlane q)) (y q) = y q := by
  rw [y_eq_basis, eulerY_basis, Nat.cast_one, one_smul]

/-- `eulerY q` vanishes on `1`. -/
theorem eulerY_one (q : R) : (eulerY q : Module.End R (QuantumPlane q)) 1 = 0 :=
  TauCeti.derivationLieAlgebra.apply_one_eq_zero (eulerY q)

@[simp]
theorem coeff_eulerY (q : R) (w : QuantumPlane q) (j k : ℕ) :
    coeff q ((eulerY q : Module.End R (QuantumPlane q)) w) (j, k) =
      (j : R) * coeff q w (j, k) :=
  coeff_diag_end _ (fun p ↦ (p.1 : R)) (fun ⟨a, b⟩ ↦ eulerY_basis q a b) w (j, k)

private def centerMulLinearMap (q : R) (D : TauCeti.derivationLieAlgebra R (QuantumPlane q)) :
    Subalgebra.center R (QuantumPlane q) →ₗ[R]
      TauCeti.derivationLieAlgebra R (QuantumPlane q) where
  toFun z := ⟨LinearMap.mulLeft R (z : QuantumPlane q) ∘ₗ (D : Module.End R (QuantumPlane q)), by
    rw [TauCeti.mem_derivationLieAlgebra]
    intro u v
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply,
      TauCeti.derivationLieAlgebra.leibniz, mul_add]
    rw [mul_assoc, ← mul_assoc (z : QuantumPlane q) u,
      ← Subalgebra.mem_center_iff.mp z.2 u, mul_assoc]⟩
  map_add' z₁ z₂ := by ext u; simp [add_mul]
  map_smul' r z := by ext u; simp

variable (R) in
/-- `R`-linear embedding sending `z ∈ Z(QuantumPlane q)` to the derivation `u ↦ z * eulerX q u`. -/
def centerEulerX (q : R) :
    Subalgebra.center R (QuantumPlane q) →ₗ[R] TauCeti.derivationLieAlgebra R (QuantumPlane q) :=
  centerMulLinearMap q (eulerX q)

variable (R) in
/-- `R`-linear embedding sending `z ∈ Z(QuantumPlane q)` to the derivation `u ↦ z * eulerY q u`. -/
def centerEulerY (q : R) :
    Subalgebra.center R (QuantumPlane q) →ₗ[R] TauCeti.derivationLieAlgebra R (QuantumPlane q) :=
  centerMulLinearMap q (eulerY q)

@[simp]
theorem centerEulerX_apply {q : R} (z : Subalgebra.center R (QuantumPlane q))
    (w : QuantumPlane q) :
    (centerEulerX R q z : Module.End R (QuantumPlane q)) w =
      (z : QuantumPlane q) * (eulerX q : Module.End R (QuantumPlane q)) w :=
  (rfl)

@[simp]
theorem centerEulerX_one (q : R) : centerEulerX R q 1 = eulerX q := by ext w; simp

/-- Action of `centerEulerX R q z` on `x q`. -/
theorem centerEulerX_x {q : R} (z : Subalgebra.center R (QuantumPlane q)) :
    (centerEulerX R q z : Module.End R (QuantumPlane q)) (x q) = (z : QuantumPlane q) * x q := by
  simp

/-- Action of `centerEulerX R q z` on `y q`. -/
theorem centerEulerX_y {q : R} (z : Subalgebra.center R (QuantumPlane q)) :
    (centerEulerX R q z : Module.End R (QuantumPlane q)) (y q) = 0 := by simp

/-- Vanishing of the `(j, 0)`-coefficient of `centerEulerX R q z (x q)`. -/
theorem coeff_centerEulerX_x_zero {q : R} (z : Subalgebra.center R (QuantumPlane q)) (j : ℕ) :
    coeff q ((centerEulerX R q z : Module.End R (QuantumPlane q)) (x q)) (j, 0) = 0 := by simp

/-- Monomial coefficient of `centerEulerX R q z (x q)` at `(j, k + 1)`. -/
theorem coeff_centerEulerX_x_succ {q : R} (z : Subalgebra.center R (QuantumPlane q)) (j k : ℕ) :
    coeff q ((centerEulerX R q z : Module.End R (QuantumPlane q)) (x q)) (j, k + 1) =
      coeff q (z : QuantumPlane q) (j, k) := by simp

@[simp]
theorem centerEulerY_apply {q : R} (z : Subalgebra.center R (QuantumPlane q))
    (w : QuantumPlane q) :
    (centerEulerY R q z : Module.End R (QuantumPlane q)) w =
      (z : QuantumPlane q) * (eulerY q : Module.End R (QuantumPlane q)) w :=
  (rfl)

@[simp]
theorem centerEulerY_one (q : R) : centerEulerY R q 1 = eulerY q := by ext w; simp

/-- Action of `centerEulerY R q z` on `x q`. -/
theorem centerEulerY_x {q : R} (z : Subalgebra.center R (QuantumPlane q)) :
    (centerEulerY R q z : Module.End R (QuantumPlane q)) (x q) = 0 := by simp

/-- Action of `centerEulerY R q z` on `y q`. -/
theorem centerEulerY_y {q : R} (z : Subalgebra.center R (QuantumPlane q)) :
    (centerEulerY R q z : Module.End R (QuantumPlane q)) (y q) = (z : QuantumPlane q) * y q := by
  simp

/-- Vanishing of the `(0, k)`-coefficient of `centerEulerY R q z (y q)`. -/
theorem coeff_centerEulerY_y_zero {q : R} (z : Subalgebra.center R (QuantumPlane q)) (k : ℕ) :
    coeff q ((centerEulerY R q z : Module.End R (QuantumPlane q)) (y q)) (0, k) = 0 := by simp

/-- Monomial coefficient of `centerEulerY R q z (y q)` at `(j + 1, k)`. -/
theorem coeff_centerEulerY_y_succ {q : R} (z : Subalgebra.center R (QuantumPlane q)) (j k : ℕ) :
    coeff q ((centerEulerY R q z : Module.End R (QuantumPlane q)) (y q)) (j + 1, k) =
      coeff q (z : QuantumPlane q) (j, k) := by
  rw [centerEulerY_y, (Subalgebra.mem_center_iff.mp z.2 (y q)).symm, coeff_y_mul_succ]

end Euler

/-! ### 2. Inner derivations on generators and automorphism conjugation -/

section InnerAndConj

variable {R : Type*} [CommRing R]

private lemma innerDerivation_apply_eq {A : Type*} [Ring A] [Algebra R A] (w u : A) :
    (TauCeti.innerDerivation R w : Module.End R A) u = w * u - u * w := by
  rw [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def]

/-- `TauCeti.innerDerivation R w` vanishes on `TauCeti.QuantumPlane q` iff `w` is central. -/
theorem innerDerivation_eq_zero_iff {q : R} (w : QuantumPlane q) :
    TauCeti.innerDerivation R w = 0 ↔ w ∈ Subalgebra.center R (QuantumPlane q) := by
  refine ⟨fun h ↦ Subalgebra.mem_center_iff.mpr fun u ↦ ?_,
    TauCeti.innerDerivation_eq_zero_of_mem_center R⟩
  have hu : (TauCeti.innerDerivation R w : Module.End R (QuantumPlane q)) u = 0 := by rw [h]; rfl
  rw [innerDerivation_apply_eq, sub_eq_zero] at hu
  exact hu.symm

/-- Two elements define the same inner derivation of `QuantumPlane q` iff their difference is
central. -/
theorem innerDerivation_eq_iff_sub_mem_center {q : R} (w w' : QuantumPlane q) :
    TauCeti.innerDerivation R w = TauCeti.innerDerivation R w' ↔
      w - w' ∈ Subalgebra.center R (QuantumPlane q) := by
  rw [← sub_eq_zero, ← map_sub, innerDerivation_eq_zero_iff]

/-- Vanishing of the `(j, 0)`-coefficient of `TauCeti.innerDerivation R w (x q)`. -/
theorem coeff_innerDerivation_x_zero (q : R) (w : QuantumPlane q) (j : ℕ) :
    coeff q ((TauCeti.innerDerivation R w : Module.End R (QuantumPlane q)) (x q)) (j, 0) = 0 := by
  rw [innerDerivation_apply_eq, coeff_sub, coeff_mul_x_zero, coeff_x_mul_zero, sub_zero]

/-- Monomial coefficient of `TauCeti.innerDerivation R w (x q)` at `(j, k + 1)`. -/
theorem coeff_innerDerivation_x_succ (q : R) (w : QuantumPlane q) (j k : ℕ) :
    coeff q ((TauCeti.innerDerivation R w : Module.End R (QuantumPlane q)) (x q)) (j, k + 1) =
      (1 - q ^ j) * coeff q w (j, k) := by
  rw [innerDerivation_apply_eq, coeff_sub, coeff_mul_x_succ, coeff_x_mul_succ]; ring

/-- Vanishing of the `(0, k)`-coefficient of `TauCeti.innerDerivation R w (y q)`. -/
theorem coeff_innerDerivation_y_zero (q : R) (w : QuantumPlane q) (k : ℕ) :
    coeff q ((TauCeti.innerDerivation R w : Module.End R (QuantumPlane q)) (y q)) (0, k) = 0 := by
  rw [innerDerivation_apply_eq, coeff_sub, coeff_mul_y_zero, coeff_y_mul_zero, sub_zero]

/-- Monomial coefficient of `TauCeti.innerDerivation R w (y q)` at `(j + 1, k)`. -/
theorem coeff_innerDerivation_y_succ (q : R) (w : QuantumPlane q) (j k : ℕ) :
    coeff q ((TauCeti.innerDerivation R w : Module.End R (QuantumPlane q)) (y q)) (j + 1, k) =
      (q ^ k - 1) * coeff q w (j, k) := by
  rw [innerDerivation_apply_eq, coeff_sub, coeff_mul_y_succ, coeff_y_mul_succ]; ring

private lemma congr_algEquiv_apply {A B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    (e : A ≃ₐ[R] B) (D : TauCeti.derivationLieAlgebra R A) (b : B) :
    (TauCeti.derivationLieAlgebraCongr e.toLinearEquiv e.map_mul D : Module.End R B) b =
      e ((D : Module.End R A) (e.symm b)) :=
  TauCeti.derivationLieAlgebraCongr_apply e.toLinearEquiv e.map_mul D b

private lemma algEquiv_mem_center {A B : Type*} [Semiring A] [Algebra R A] [Semiring B]
    [Algebra R B] (e : A ≃ₐ[R] B) {z : A} (hz : z ∈ Subalgebra.center R A) :
    e z ∈ Subalgebra.center R B := by
  rw [Subalgebra.mem_center_iff] at hz ⊢
  intro b
  calc
    b * e z = e (e.symm b * z) := by simp [map_mul]
    _ = e (z * e.symm b) := by rw [hz (e.symm b)]
    _ = e z * b := by simp [map_mul]

/-- Diagonal torus automorphisms preserve the center of `TauCeti.QuantumPlane q`. -/
theorem diagAlgEquiv_mem_center (q : R) (μ₁ μ₂ : Rˣ) {z : QuantumPlane q}
    (hz : z ∈ Subalgebra.center R (QuantumPlane q)) :
    diagAlgEquiv q μ₁ μ₂ z ∈ Subalgebra.center R (QuantumPlane q) :=
  algEquiv_mem_center (diagAlgEquiv q μ₁ μ₂) hz

/-- Diagonal torus automorphisms fix `eulerX q` under conjugation. -/
@[simp]
theorem derivationLieAlgebraCongr_diagAlgEquiv_eulerX (q : R) (μ₁ μ₂ : Rˣ) :
    TauCeti.derivationLieAlgebraCongr (diagAlgEquiv q μ₁ μ₂).toLinearEquiv
      (diagAlgEquiv q μ₁ μ₂).map_mul (eulerX q) = eulerX q := by
  refine derivation_ext ?_ ?_
  · rw [congr_algEquiv_apply]; simp [smul_smul]
  · rw [congr_algEquiv_apply]; simp

/-- Diagonal torus automorphisms fix `eulerY q` under conjugation. -/
@[simp]
theorem derivationLieAlgebraCongr_diagAlgEquiv_eulerY (q : R) (μ₁ μ₂ : Rˣ) :
    TauCeti.derivationLieAlgebraCongr (diagAlgEquiv q μ₁ μ₂).toLinearEquiv
      (diagAlgEquiv q μ₁ μ₂).map_mul (eulerY q) = eulerY q := by
  refine derivation_ext ?_ ?_
  · rw [congr_algEquiv_apply]; simp
  · rw [congr_algEquiv_apply]; simp [smul_smul]

/-- Conjugating `centerEulerX R q z` by `diagAlgEquiv q μ₁ μ₂` acts via `diagAlgEquiv` on `z`. -/
@[simp]
theorem derivationLieAlgebraCongr_diagAlgEquiv_centerEulerX (q : R) (μ₁ μ₂ : Rˣ)
    (z : Subalgebra.center R (QuantumPlane q)) :
    TauCeti.derivationLieAlgebraCongr (diagAlgEquiv q μ₁ μ₂).toLinearEquiv
      (diagAlgEquiv q μ₁ μ₂).map_mul (centerEulerX R q z) =
      centerEulerX R q ⟨diagAlgEquiv q μ₁ μ₂ z.1, diagAlgEquiv_mem_center q μ₁ μ₂ z.2⟩ := by
  refine derivation_ext ?_ ?_
  · rw [congr_algEquiv_apply]; simp [smul_smul]
  · rw [congr_algEquiv_apply]; simp

/-- Conjugating `centerEulerY R q z` by `diagAlgEquiv q μ₁ μ₂` acts via `diagAlgEquiv` on `z`. -/
@[simp]
theorem derivationLieAlgebraCongr_diagAlgEquiv_centerEulerY (q : R) (μ₁ μ₂ : Rˣ)
    (z : Subalgebra.center R (QuantumPlane q)) :
    TauCeti.derivationLieAlgebraCongr (diagAlgEquiv q μ₁ μ₂).toLinearEquiv
      (diagAlgEquiv q μ₁ μ₂).map_mul (centerEulerY R q z) =
      centerEulerY R q ⟨diagAlgEquiv q μ₁ μ₂ z.1, diagAlgEquiv_mem_center q μ₁ μ₂ z.2⟩ := by
  refine derivation_ext ?_ ?_
  · rw [congr_algEquiv_apply]; simp
  · rw [congr_algEquiv_apply]; simp [smul_smul]

end InnerAndConj

/-! ### 3. Leibniz coefficient relations and Alev–Chamarie decomposition -/

section LeibnizRelations

variable {R : Type*} [CommRing R]

private lemma coe_add_apply {q : R} (D E : TauCeti.derivationLieAlgebra R (QuantumPlane q))
    (w : QuantumPlane q) :
    (((D + E : TauCeti.derivationLieAlgebra R (QuantumPlane q)) :
      Module.End R (QuantumPlane q)) w) =
      (D : Module.End R (QuantumPlane q)) w + (E : Module.End R (QuantumPlane q)) w :=
  (rfl)

private lemma coe_zero_apply {q : R} (w : QuantumPlane q) :
    (((0 : TauCeti.derivationLieAlgebra R (QuantumPlane q)) :
      Module.End R (QuantumPlane q)) w) = 0 :=
  (rfl)

private lemma derivation_x_mul_y_rel {q : R}
    (D : TauCeti.derivationLieAlgebra R (QuantumPlane q)) :
    ((D : Module.End R (QuantumPlane q)) (x q) * y q -
        q • (y q * (D : Module.End R (QuantumPlane q)) (x q))) +
      (x q * (D : Module.End R (QuantumPlane q)) (y q) -
        q • ((D : Module.End R (QuantumPlane q)) (y q) * x q)) = 0 := by
  have h := sub_eq_zero.mpr (congrArg (D : Module.End R (QuantumPlane q)) (x_mul_y q))
  rw [TauCeti.derivationLieAlgebra.leibniz, map_smul, TauCeti.derivationLieAlgebra.leibniz,
    smul_add] at h
  abel_nf at h ⊢
  exact h

section DomainRelations

variable [IsDomain R]

/-- Over an integral domain with `q ≠ 1`, every `R`-derivation `D` of `TauCeti.QuantumPlane q`
satisfies `coeff q (D (x q)) (j, 0) = 0`. -/
theorem coeff_derivation_x_zero {q : R} (hq1 : q ≠ 1)
    (D : TauCeti.derivationLieAlgebra R (QuantumPlane q)) (j : ℕ) :
    coeff q ((D : Module.End R (QuantumPlane q)) (x q)) (j, 0) = 0 := by
  have hc := congrArg (fun w ↦ coeff q w (j + 1, 0)) (derivation_x_mul_y_rel D)
  simp only [coeff_add, coeff_sub, coeff_smul, coeff_mul_y_succ, pow_zero, one_mul,
    coeff_y_mul_succ, coeff_x_mul_zero, coeff_mul_x_zero, mul_zero, sub_zero, add_zero,
    coeff_zero] at hc
  have hmul : (1 - q) * coeff q ((D : Module.End R (QuantumPlane q)) (x q)) (j, 0) = 0 := by
    rw [sub_mul, one_mul, hc]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hq1.symm)

/-- Over an integral domain with `q ≠ 1`, every `R`-derivation `D` of `TauCeti.QuantumPlane q`
satisfies `coeff q (D (y q)) (0, k) = 0`. -/
theorem coeff_derivation_y_zero {q : R} (hq1 : q ≠ 1)
    (D : TauCeti.derivationLieAlgebra R (QuantumPlane q)) (k : ℕ) :
    coeff q ((D : Module.End R (QuantumPlane q)) (y q)) (0, k) = 0 := by
  have hc := congrArg (fun w ↦ coeff q w (0, k + 1)) (derivation_x_mul_y_rel D)
  simp only [coeff_add, coeff_sub, coeff_smul, coeff_mul_y_zero, coeff_y_mul_zero, mul_zero,
    sub_zero, zero_add, coeff_x_mul_succ, pow_zero, one_mul, coeff_mul_x_succ, coeff_zero] at hc
  have hmul : (1 - q) * coeff q ((D : Module.End R (QuantumPlane q)) (y q)) (0, k) = 0 := by
    rw [sub_mul, one_mul, hc]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hq1.symm)

/-- Over an integral domain with `q ≠ 0`, the interior monomial coefficients of `D (x q)` and
`D (y q)` satisfy `(q ^ k - 1) * coeff q (D (x q)) (j, k + 1) +
(q ^ j - 1) * coeff q (D (y q)) (j + 1, k) = 0`. -/
theorem coeff_derivation_compat {q : R} (hq0 : q ≠ 0)
    (D : TauCeti.derivationLieAlgebra R (QuantumPlane q)) (j k : ℕ) :
    (q ^ k - 1) * coeff q ((D : Module.End R (QuantumPlane q)) (x q)) (j, k + 1) +
      (q ^ j - 1) * coeff q ((D : Module.End R (QuantumPlane q)) (y q)) (j + 1, k) = 0 := by
  have hc := congrArg (fun w ↦ coeff q w (j + 1, k + 1)) (derivation_x_mul_y_rel D)
  simp only [coeff_add, coeff_sub, coeff_smul, coeff_mul_y_succ, coeff_y_mul_succ,
    coeff_x_mul_succ, coeff_mul_x_succ, coeff_zero, pow_succ] at hc
  have hqmul :
      q * ((q ^ k - 1) * coeff q ((D : Module.End R (QuantumPlane q)) (x q)) (j, k + 1) +
        (q ^ j - 1) * coeff q ((D : Module.End R (QuantumPlane q)) (y q)) (j + 1, k)) = 0 := by
    rw [← hc]; ring
  exact (mul_eq_zero.mp hqmul).resolve_left hq0

/-- Direct-sum independence of inner derivations and central-Euler derivations over an integral
domain: `innerDerivation R w + centerEulerX R q z₁ + centerEulerY R q z₂ = 0` holds iff all three
summands vanish. -/
theorem inner_add_centerEuler_eq_zero_iff {q : R} (w : QuantumPlane q)
    (z₁ z₂ : Subalgebra.center R (QuantumPlane q)) :
    TauCeti.innerDerivation R w + centerEulerX R q z₁ + centerEulerY R q z₂ = 0 ↔
      TauCeti.innerDerivation R w = 0 ∧ z₁ = 0 ∧ z₂ = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hw, hz₁, hz₂⟩ ↦ by simp [hw, hz₁, hz₂]⟩
  have hz₁ : z₁ = 0 := Subtype.ext <| eq_of_coeff_eq fun ⟨j, k⟩ ↦ by
    rw [Subalgebra.coe_zero, coeff_zero]
    by_contra hne
    obtain ⟨hqj, _⟩ := (mem_center_iff z₁.1).mp z₁.2 j k hne
    have hx := congrArg (fun D : TauCeti.derivationLieAlgebra R (QuantumPlane q) ↦
      coeff q ((D : Module.End R (QuantumPlane q)) (x q)) (j, k + 1)) h
    simp only [coe_add_apply, coe_zero_apply, coeff_add, coeff_zero, coeff_innerDerivation_x_succ,
      coeff_centerEulerX_x_succ, centerEulerY_x, hqj, sub_self, zero_mul, zero_add, add_zero] at hx
    exact hne hx
  have hz₂ : z₂ = 0 := Subtype.ext <| eq_of_coeff_eq fun ⟨j, k⟩ ↦ by
    rw [Subalgebra.coe_zero, coeff_zero]
    by_contra hne
    obtain ⟨_, hqk⟩ := (mem_center_iff z₂.1).mp z₂.2 j k hne
    have hy := congrArg (fun D : TauCeti.derivationLieAlgebra R (QuantumPlane q) ↦
      coeff q ((D : Module.End R (QuantumPlane q)) (y q)) (j + 1, k)) h
    simp only [coe_add_apply, coe_zero_apply, coeff_add, coeff_zero, coeff_innerDerivation_y_succ,
      centerEulerX_y, coeff_centerEulerY_y_succ, hqk, sub_self, zero_mul, zero_add] at hy
    exact hne hy
  subst hz₁ hz₂
  exact ⟨by simpa using h, rfl, rfl⟩

/-- Uniqueness of the decomposition into an inner derivation plus central-Euler derivations over an
integral domain. -/
theorem inner_add_centerEuler_eq_iff {q : R} (w w' : QuantumPlane q)
    (z₁ z₁' z₂ z₂' : Subalgebra.center R (QuantumPlane q)) :
    TauCeti.innerDerivation R w + centerEulerX R q z₁ + centerEulerY R q z₂ =
      TauCeti.innerDerivation R w' + centerEulerX R q z₁' + centerEulerY R q z₂' ↔
        TauCeti.innerDerivation R w = TauCeti.innerDerivation R w' ∧ z₁ = z₁' ∧ z₂ = z₂' := by
  rw [← sub_eq_zero]
  have hsub :
      (TauCeti.innerDerivation R w + centerEulerX R q z₁ + centerEulerY R q z₂) -
        (TauCeti.innerDerivation R w' + centerEulerX R q z₁' + centerEulerY R q z₂') =
        TauCeti.innerDerivation R (w - w') + centerEulerX R q (z₁ - z₁') +
          centerEulerY R q (z₂ - z₂') := by
    rw [map_sub, map_sub, map_sub]; abel
  rw [hsub, inner_add_centerEuler_eq_zero_iff, map_sub]
  simp only [sub_eq_zero]

/-- Center-coset form of uniqueness for `innerDerivation R w + centerEulerX R q z₁ +
centerEulerY R q z₂`. -/
theorem inner_add_centerEuler_eq_iff_sub_mem_center {q : R} (w w' : QuantumPlane q)
    (z₁ z₁' z₂ z₂' : Subalgebra.center R (QuantumPlane q)) :
    TauCeti.innerDerivation R w + centerEulerX R q z₁ + centerEulerY R q z₂ =
      TauCeti.innerDerivation R w' + centerEulerX R q z₁' + centerEulerY R q z₂' ↔
        w - w' ∈ Subalgebra.center R (QuantumPlane q) ∧ z₁ = z₁' ∧ z₂ = z₂' := by
  rw [inner_add_centerEuler_eq_iff, innerDerivation_eq_iff_sub_mem_center]

/-- Over an integral domain, `innerDerivation R w + a • eulerX q + b • eulerY q = 0` holds iff
`innerDerivation R w = 0`, `a = 0`, and `b = 0`. -/
theorem inner_add_smul_euler_eq_zero_iff {q : R} (w : QuantumPlane q) (a b : R) :
    TauCeti.innerDerivation R w + a • eulerX q + b • eulerY q = 0 ↔
      TauCeti.innerDerivation R w = 0 ∧ a = 0 ∧ b = 0 := by
  have ha : a • eulerX q = centerEulerX R q (a • 1) := by rw [map_smul, centerEulerX_one]
  have hb : b • eulerY q = centerEulerY R q (b • 1) := by rw [map_smul, centerEulerY_one]
  have h1 : ∀ c : R, (c • (1 : Subalgebra.center R (QuantumPlane q)) = 0) ↔ c = 0 := fun c ↦
    ⟨fun hc ↦ by
      simpa using congrArg (fun z : Subalgebra.center R (QuantumPlane q) ↦ coeff q z.1 (0, 0)) hc,
      fun hc ↦ by simp [hc]⟩
  rw [ha, hb, inner_add_centerEuler_eq_zero_iff, h1 a, h1 b]

/-- Equality criterion for `innerDerivation R w + a • eulerX q + b • eulerY q` over an integral
domain. -/
theorem inner_add_smul_euler_eq_iff {q : R} (w w' : QuantumPlane q) (a a' b b' : R) :
    TauCeti.innerDerivation R w + a • eulerX q + b • eulerY q =
      TauCeti.innerDerivation R w' + a' • eulerX q + b' • eulerY q ↔
        TauCeti.innerDerivation R w = TauCeti.innerDerivation R w' ∧ a = a' ∧ b = b' := by
  rw [← sub_eq_zero]
  have hsub :
      (TauCeti.innerDerivation R w + a • eulerX q + b • eulerY q) -
        (TauCeti.innerDerivation R w' + a' • eulerX q + b' • eulerY q) =
        TauCeti.innerDerivation R (w - w') + (a - a') • eulerX q + (b - b') • eulerY q := by
    rw [map_sub, sub_smul, sub_smul]; abel
  rw [hsub, inner_add_smul_euler_eq_zero_iff, map_sub]
  simp only [sub_eq_zero]

/-- Away from roots of unity, two decompositions `innerDerivation R w + a • eulerX q +
b • eulerY q` agree iff `w - w'` is a scalar and `a = a'`, `b = b'`. -/
theorem inner_add_smul_euler_eq_iff_of_not_isRootOfUnity {q : R}
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (w w' : QuantumPlane q) (a a' b b' : R) :
    TauCeti.innerDerivation R w + a • eulerX q + b • eulerY q =
      TauCeti.innerDerivation R w' + a' • eulerX q + b' • eulerY q ↔
        (∃ c : R, w - w' = algebraMap R (QuantumPlane q) c) ∧ a = a' ∧ b = b' := by
  rw [inner_add_smul_euler_eq_iff, innerDerivation_eq_iff_sub_mem_center,
    mem_center_iff_of_not_isRootOfUnity hq]

end DomainRelations

end LeibnizRelations

section Decomposition

variable {K : Type*} [Field K]

/-- **Alev–Chamarie derivation decomposition**: over a field `K` with `q ≠ 0` and `q ≠ 1`, every
`K`-derivation `D` of `TauCeti.QuantumPlane q` decomposes as
`TauCeti.innerDerivation K w + centerEulerX K q z₁ + centerEulerY K q z₂`. -/
theorem derivation_eq_inner_add_centerEuler {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (D : TauCeti.derivationLieAlgebra K (QuantumPlane q)) :
    ∃ (w : QuantumPlane q) (z₁ z₂ : Subalgebra.center K (QuantumPlane q)),
      D = TauCeti.innerDerivation K w + centerEulerX K q z₁ + centerEulerY K q z₂ := by
  classical
  set u := (D : Module.End K (QuantumPlane q)) (x q)
  set v := (D : Module.End K (QuantumPlane q)) (y q)
  set S : Finset (ℕ × ℕ) :=
    (((basis q).repr u).support.image fun p ↦ (p.1, p.2 - 1)) ∪
      (((basis q).repr v).support.image fun p ↦ (p.1 - 1, p.2))
  have hu_out : ∀ j k, (j, k) ∉ S → coeff q u (j, k + 1) = 0 := fun j k hnot ↦ by
    rw [coeff_def]
    exact Finsupp.notMem_support_iff.mp fun hmem ↦
      hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(j, k + 1), hmem, rfl⟩))
  have hv_out : ∀ j k, (j, k) ∉ S → coeff q v (j + 1, k) = 0 := fun j k hnot ↦ by
    rw [coeff_def]
    exact Finsupp.notMem_support_iff.mp fun hmem ↦
      hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j + 1, k), hmem, rfl⟩))
  let cw : ℕ × ℕ → K := fun ⟨j, k⟩ ↦
    if q ^ j ≠ 1 then coeff q u (j, k + 1) / (1 - q ^ j)
    else if q ^ k ≠ 1 then coeff q v (j + 1, k) / (q ^ k - 1) else 0
  let cz₁ : ℕ × ℕ → K := fun ⟨j, k⟩ ↦ if q ^ j = 1 ∧ q ^ k = 1 then coeff q u (j, k + 1) else 0
  let cz₂ : ℕ × ℕ → K := fun ⟨j, k⟩ ↦ if q ^ j = 1 ∧ q ^ k = 1 then coeff q v (j + 1, k) else 0
  let w : QuantumPlane q := ∑ p ∈ S, cw p • basis q p
  let z₁_val : QuantumPlane q := ∑ p ∈ S, cz₁ p • basis q p
  let z₂_val : QuantumPlane q := ∑ p ∈ S, cz₂ p • basis q p
  have hcw : ∀ j k, coeff q w (j, k) = cw (j, k) := fun j k ↦ by
    rw [coeff_sum_basis]
    split_ifs with hmem
    · rfl
    · simp only [cw, hu_out j k hmem, hv_out j k hmem, zero_div, ite_self]
  have hcz₁ : ∀ j k, coeff q z₁_val (j, k) = cz₁ (j, k) := fun j k ↦ by
    rw [coeff_sum_basis]
    split_ifs with hmem
    · rfl
    · simp only [cz₁, hu_out j k hmem, ite_self]
  have hcz₂ : ∀ j k, coeff q z₂_val (j, k) = cz₂ (j, k) := fun j k ↦ by
    rw [coeff_sum_basis]
    split_ifs with hmem
    · rfl
    · simp only [cz₂, hv_out j k hmem, ite_self]
  have hz₁ : z₁_val ∈ Subalgebra.center K (QuantumPlane q) :=
    (mem_center_iff z₁_val).mpr fun j k hne ↦ by
      rw [hcz₁] at hne; by_contra hnot; exact hne (by simp [cz₁, hnot])
  have hz₂ : z₂_val ∈ Subalgebra.center K (QuantumPlane q) :=
    (mem_center_iff z₂_val).mpr fun j k hne ↦ by
      rw [hcz₂] at hne; by_contra hnot; exact hne (by simp [cz₂, hnot])
  refine ⟨w, ⟨z₁_val, hz₁⟩, ⟨z₂_val, hz₂⟩, derivation_ext ?_ ?_⟩
  · refine eq_of_coeff_eq fun ⟨j, m⟩ ↦ ?_
    cases m with
    | zero =>
      simp only [coe_add_apply, coeff_add, coeff_innerDerivation_x_zero,
        coeff_centerEulerX_x_zero, centerEulerY_x, add_zero]
      exact coeff_derivation_x_zero hq1 D j
    | succ k =>
      simp only [coe_add_apply, coeff_add, coeff_innerDerivation_x_succ,
        coeff_centerEulerX_x_succ, centerEulerY_x, hcw, hcz₁, cw, cz₁]
      rw [coeff_zero, add_zero]
      by_cases hqj : q ^ j = 1
      · simp only [hqj, ne_eq, not_true_eq_false, ↓reduceIte, sub_self, zero_mul, zero_add,
          true_and]
        by_cases hqk : q ^ k = 1
        · simp only [hqk, ↓reduceIte]; rfl
        · simp only [hqk, ↓reduceIte]
          have hrel := coeff_derivation_compat hq0 D j k
          rw [hqj, sub_self, zero_mul, add_zero] at hrel
          exact (mul_eq_zero.mp hrel).resolve_left (sub_ne_zero.mpr hqk)
      · simp only [hqj, ne_eq, not_false_eq_true, ↓reduceIte, false_and, add_zero]
        exact (mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hqj))).symm
  · refine eq_of_coeff_eq fun ⟨m, k⟩ ↦ ?_
    cases m with
    | zero =>
      simp only [coe_add_apply, coeff_add, coeff_innerDerivation_y_zero, centerEulerX_y,
        coeff_centerEulerY_y_zero, add_zero]
      exact coeff_derivation_y_zero hq1 D k
    | succ j =>
      simp only [coe_add_apply, coeff_add, coeff_innerDerivation_y_succ, centerEulerX_y,
        coeff_centerEulerY_y_succ, hcw, hcz₂, cw, cz₂]
      rw [coeff_zero, add_zero]
      have hrel := coeff_derivation_compat hq0 D j k
      by_cases hqj : q ^ j = 1
      · simp only [hqj, ne_eq, not_true_eq_false, ↓reduceIte, true_and]
        by_cases hqk : q ^ k = 1
        · simp only [hqk, sub_self, zero_mul, zero_add, not_true_eq_false, ↓reduceIte]; rfl
        · simp only [hqk, not_false_eq_true, ↓reduceIte, add_zero]
          exact (mul_div_cancel₀ _ (sub_ne_zero.mpr hqk)).symm
      · simp only [hqj, ne_eq, not_false_eq_true, ↓reduceIte, false_and, add_zero]
        have h1qj : 1 - q ^ j ≠ 0 := sub_ne_zero.mpr (Ne.symm hqj)
        have hnum : (q ^ k - 1) * coeff q u (j, k + 1) = (1 - q ^ j) * coeff q v (j + 1, k) := by
          calc
            (q ^ k - 1) * coeff q u (j, k + 1) =
                ((q ^ k - 1) * coeff q u (j, k + 1) + (q ^ j - 1) * coeff q v (j + 1, k)) -
                  (q ^ j - 1) * coeff q v (j + 1, k) := by ring
            _ = 0 - (q ^ j - 1) * coeff q v (j + 1, k) := by rw [hrel]
            _ = (1 - q ^ j) * coeff q v (j + 1, k) := by ring
        rw [← mul_div_assoc, hnum, mul_div_cancel_left₀ _ h1qj]

/-- Away from roots of unity (`q ≠ 0` and `q ^ n ≠ 1` for all `n > 0`), every `K`-derivation `D`
of `TauCeti.QuantumPlane q` is of the form
`TauCeti.innerDerivation K w + a • eulerX q + b • eulerY q`, with `a, b : K` unique and `w` unique
up to scalars. -/
theorem derivation_eq_inner_add_smul_euler_of_not_isRootOfUnity {q : K} (hq0 : q ≠ 0)
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (D : TauCeti.derivationLieAlgebra K (QuantumPlane q)) :
    ∃ (w : QuantumPlane q) (a b : K),
      D = TauCeti.innerDerivation K w + a • eulerX q + b • eulerY q ∧
        ∀ (w' : QuantumPlane q) (a' b' : K),
          D = TauCeti.innerDerivation K w' + a' • eulerX q + b' • eulerY q →
            (∃ c : K, w - w' = algebraMap K (QuantumPlane q) c) ∧ a' = a ∧ b' = b := by
  have hq1 : q ≠ 1 := by simpa using hq 1 Nat.one_pos
  obtain ⟨w, z₁, z₂, hD⟩ := derivation_eq_inner_add_centerEuler hq0 hq1 D
  obtain ⟨a, ha⟩ := (mem_center_iff_of_not_isRootOfUnity hq z₁.1).mp z₁.2
  obtain ⟨b, hb⟩ := (mem_center_iff_of_not_isRootOfUnity hq z₂.1).mp z₂.2
  have hz₁ : z₁ = a • 1 := Subtype.ext (by rw [ha, Algebra.algebraMap_eq_smul_one]; rfl)
  have hz₂ : z₂ = b • 1 := Subtype.ext (by rw [hb, Algebra.algebraMap_eq_smul_one]; rfl)
  rw [hz₁, hz₂, map_smul, map_smul, centerEulerX_one, centerEulerY_one] at hD
  refine ⟨w, a, b, hD, fun w' a' b' hD' ↦ ?_⟩
  rcases (inner_add_smul_euler_eq_iff_of_not_isRootOfUnity hq w w' a a' b b').mp
      (hD.symm.trans hD') with ⟨hc, ha', hb'⟩
  exact ⟨hc, ha'.symm, hb'.symm⟩

end Decomposition

/-! ### 4. Concrete witnesses over `ℚ` at `q = 2` and `q = -1` -/

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- At `q = 2` over `ℚ`, the Euler derivation `eulerX (2 : ℚ)` is not an inner derivation. -/
theorem ratTwo_eulerX_not_mem_inner :
    eulerX (2 : ℚ) ∉
      LinearMap.range (TauCeti.innerDerivation ℚ (A := QuantumPlane (2 : ℚ))).toLinearMap := by
  rintro ⟨w, hw⟩
  have h0 :
      TauCeti.innerDerivation ℚ w + (-1 : ℚ) • eulerX (2 : ℚ) + (0 : ℚ) • eulerY (2 : ℚ) = 0 := by
    rw [← LieHom.coe_toLinearMap, hw, neg_one_smul, zero_smul, add_neg_cancel, zero_add]
  have h1 := ((inner_add_smul_euler_eq_zero_iff w (-1 : ℚ) (0 : ℚ)).mp h0).2.1
  norm_num at h1

/-- At `q = 2` over `ℚ`, every `ℚ`-derivation of `TauCeti.QuantumPlane (2 : ℚ)` decomposes as
`TauCeti.innerDerivation ℚ w + a • eulerX (2 : ℚ) + b • eulerY (2 : ℚ)`. -/
theorem ratTwo_derivation_eq_inner_add_smul_euler
    (D : TauCeti.derivationLieAlgebra ℚ (QuantumPlane (2 : ℚ))) :
    ∃ (w : QuantumPlane (2 : ℚ)) (a b : ℚ),
      D = TauCeti.innerDerivation ℚ w + a • eulerX (2 : ℚ) + b • eulerY (2 : ℚ) := by
  obtain ⟨w, z₁, z₂, hD⟩ := derivation_eq_inner_add_centerEuler (by norm_num) (by norm_num) D
  have hm1 : z₁.1 ∈ (⊥ : Subalgebra ℚ (QuantumPlane (2 : ℚ))) := by
    rw [← ratTwo_center_eq_bot]; exact z₁.2
  have hm2 : z₂.1 ∈ (⊥ : Subalgebra ℚ (QuantumPlane (2 : ℚ))) := by
    rw [← ratTwo_center_eq_bot]; exact z₂.2
  obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hm1
  obtain ⟨b, hb⟩ := Algebra.mem_bot.mp hm2
  have hz₁ : z₁ = a • 1 := Subtype.ext (by rw [← ha, Algebra.algebraMap_eq_smul_one]; rfl)
  have hz₂ : z₂ = b • 1 := Subtype.ext (by rw [← hb, Algebra.algebraMap_eq_smul_one]; rfl)
  rw [hz₁, hz₂, map_smul, map_smul, centerEulerX_one, centerEulerY_one] at hD
  exact ⟨w, a, b, hD⟩

/-- At `q = -1` over `ℚ`, `centerEulerX ℚ (-1) ⟨x (-1)^2, ...⟩` does not lie in the span of inner
derivations and scalar Euler derivations. -/
theorem ratNegOne_centerEulerX_not_inner_add_smul_euler
    (w : QuantumPlane (-1 : ℚ)) (a b : ℚ) :
    centerEulerX ℚ (-1 : ℚ) ⟨x (-1 : ℚ) ^ 2, x_pow_mem_center (by norm_num)⟩ ≠
      TauCeti.innerDerivation ℚ w + a • eulerX (-1 : ℚ) + b • eulerY (-1 : ℚ) := by
  intro h
  have hlhs :
      TauCeti.innerDerivation ℚ (0 : QuantumPlane (-1 : ℚ)) +
        centerEulerX ℚ (-1 : ℚ) ⟨x (-1 : ℚ) ^ 2, x_pow_mem_center (by norm_num)⟩ +
        centerEulerY ℚ (-1 : ℚ) 0 =
      TauCeti.innerDerivation ℚ w + centerEulerX ℚ (-1 : ℚ) (a • 1) +
        centerEulerY ℚ (-1 : ℚ) (b • 1) := by simpa [map_smul] using h
  have hz := ((inner_add_centerEuler_eq_iff _ _ _ _ _ _).mp hlhs).2.1
  refine ratNegOne_center_nontrivial.2 (Algebra.mem_bot.mpr ⟨a, ?_⟩)
  simpa [Algebra.algebraMap_eq_smul_one] using (congrArg Subtype.val hz).symm

/-- At `q = -1` over `ℚ`, `centerEulerX ℚ (-1) ⟨x (-1)^2, ...⟩` is not fixed under conjugation by
`diagAlgEquiv (-1 : ℚ) 2 1`. -/
theorem ratNegOne_centerEulerX_not_fixed_diagAlgEquiv :
    TauCeti.derivationLieAlgebraCongr
      (diagAlgEquiv (-1 : ℚ) (Units.mk0 (2 : ℚ) (by norm_num)) 1).toLinearEquiv
      (diagAlgEquiv (-1 : ℚ) (Units.mk0 (2 : ℚ) (by norm_num)) 1).map_mul
      (centerEulerX ℚ (-1 : ℚ) ⟨x (-1 : ℚ) ^ 2, x_pow_mem_center (by norm_num)⟩) ≠
    centerEulerX ℚ (-1 : ℚ) ⟨x (-1 : ℚ) ^ 2, x_pow_mem_center (by norm_num)⟩ := by
  rw [derivationLieAlgebraCongr_diagAlgEquiv_centerEulerX]
  intro h
  have hc := congrArg
    (fun D : TauCeti.derivationLieAlgebra ℚ (QuantumPlane (-1 : ℚ)) ↦
      coeff (-1 : ℚ) ((D : Module.End ℚ (QuantumPlane (-1 : ℚ))) (x (-1 : ℚ))) (0, 3)) h
  rw [coeff_centerEulerX_x_succ, coeff_centerEulerX_x_succ, coeff_diagAlgEquiv] at hc
  have hx2 : coeff (-1 : ℚ) (x (-1 : ℚ) ^ 2) (0, 2) = 1 := by
    have hb : x (-1 : ℚ) ^ 2 = basis (-1 : ℚ) (0, 2) := by rw [basis_apply, pow_zero, one_mul]
    rw [hb, coeff_basis]; simp
  rw [hx2] at hc; norm_num at hc

end Witnesses

end TauCeti.QuantumPlane
