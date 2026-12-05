module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.RingTheory.Derivation.PolynomialLift
public import PaperLib.RingTheory.DifferentialOperator.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Formal Differential and Integro-Differential Operators over Jet Space

This module defines the additive group of formal linear differential operators `JetDiffOp R`
($\sum_k a_k D_x^k$ with coefficients $a_k \in R[X_n : n \in \mathbb{N}]$), their $R$-linear
action on `MvPolynomial ℕ R`, and the additive group `JetIntDiffOp R` pairing a local formal
differential operator with a nonlocal tensor-product term in
`MvPolynomial ℕ R ⊗[R] MvPolynomial ℕ R`, together with the canonical bridge proving that
bounded-order differential operators act as elements of `TauCeti.differentialOperators`.

## Main definitions

- `MvPolynomial.JetDiffOp`: formal differential operators $\sum_k a_k D_x^k$ over
  `MvPolynomial ℕ R`.
- `MvPolynomial.JetIntDiffOp`: additive carrier pairing a local formal differential operator in
  `JetDiffOp R` with a nonlocal term in `MvPolynomial ℕ R ⊗[R] MvPolynomial ℕ R`.

## Main theorems

- `MvPolynomial.JetDiffOp.toLinearMap_mem_differentialOperators`: if all nonzero coefficients of
  `P` have order `≤ m`, then its linear action on `MvPolynomial ℕ R` lies in
  `TauCeti.differentialOperators R (MvPolynomial ℕ R) (MvPolynomial ℕ R) (MvPolynomial ℕ R) m`.
- `MvPolynomial.JetDiffOp.toLinearMap_term_mem_differentialOperators`,
  `MvPolynomial.JetDiffOp.toLinearMap_ofPoly_mem_differentialOperators`, and
  `MvPolynomial.JetDiffOp.toLinearMap_dxPow_mem_differentialOperators`: specializations for
  single-term, multiplication, and pure derivative operators.
- `MvPolynomial.JetDiffOp.toLinearMap_dxPow_one_not_mem_differentialOperators_zero`: over any
  nontrivial commutative ring `R`, $D_x$ maps $X_0$ to $X_1 \neq 0$ and does not lie in order `0`.
-/

public section

namespace MvPolynomial

open TauCeti
open scoped TensorProduct

/-- A formal linear differential operator $\sum_k a_k D_x^k$ with differential-polynomial
coefficients $a_k \in R[X_n : n \in \mathbb{N}]$. -/
@[ext]
structure JetDiffOp (R : Type*) [CommRing R] where
  /-- Coefficient of $D_x^k$ in the normalized right-derivative expansion. -/
  coeff : ℕ →₀ MvPolynomial ℕ R

namespace JetDiffOp

variable {R : Type*} [CommRing R]

/-- Zero differential operator. -/
noncomputable def zero : JetDiffOp R := ⟨0⟩

/-- Addition of differential operators. -/
noncomputable def add (P Q : JetDiffOp R) : JetDiffOp R := ⟨P.coeff + Q.coeff⟩

/-- Negation of a differential operator. -/
noncomputable def neg (P : JetDiffOp R) : JetDiffOp R := ⟨-P.coeff⟩

/-- Subtraction of differential operators. -/
noncomputable def sub (P Q : JetDiffOp R) : JetDiffOp R := ⟨P.coeff - Q.coeff⟩

/-- Multiplication operator $a \, \mathrm{I}$ (order $0$). -/
noncomputable def ofPoly (a : MvPolynomial ℕ R) : JetDiffOp R :=
  ⟨Finsupp.single 0 a⟩

/-- Single term $a \, D_x^k$. -/
noncomputable def term (k : ℕ) (a : MvPolynomial ℕ R) : JetDiffOp R :=
  ⟨Finsupp.single k a⟩

/-- Pure derivative operator $D_x^k$. -/
noncomputable def dxPow (k : ℕ) : JetDiffOp R :=
  term k 1

/-- Zero instance on `JetDiffOp R`. -/
noncomputable instance instZero : Zero (JetDiffOp R) := ⟨zero⟩

/-- Addition instance on `JetDiffOp R`. -/
noncomputable instance instAdd : Add (JetDiffOp R) := ⟨add⟩

/-- Negation instance on `JetDiffOp R`. -/
noncomputable instance instNeg : Neg (JetDiffOp R) := ⟨neg⟩

/-- Subtraction instance on `JetDiffOp R`. -/
noncomputable instance instSub : Sub (JetDiffOp R) := ⟨sub⟩

@[simp] lemma coeff_zero (k : ℕ) : (0 : JetDiffOp R).coeff k = 0 := by rfl

@[simp] lemma coeff_add (P Q : JetDiffOp R) (k : ℕ) :
    (P + Q).coeff k = P.coeff k + Q.coeff k := by rfl

@[simp] lemma coeff_neg (P : JetDiffOp R) (k : ℕ) : (-P).coeff k = -P.coeff k := by rfl

@[simp] lemma coeff_sub (P Q : JetDiffOp R) (k : ℕ) :
    (P - Q).coeff k = P.coeff k - Q.coeff k := by rfl

@[simp] lemma coeff_ofPoly (a : MvPolynomial ℕ R) (k : ℕ) :
    (ofPoly a).coeff k = Finsupp.single 0 a k := by rfl

@[simp] lemma coeff_term (m : ℕ) (a : MvPolynomial ℕ R) (k : ℕ) :
    (term m a).coeff k = Finsupp.single m a k := by rfl

@[simp] lemma coeff_dxPow (m k : ℕ) :
    (dxPow (R := R) m).coeff k = Finsupp.single m (1 : MvPolynomial ℕ R) k := by rfl

/-- Additive commutative group instance on `JetDiffOp R`. -/
noncomputable instance instAddCommGroup : AddCommGroup (JetDiffOp R) where
  add := (· + ·)
  add_assoc a b c := by
    refine JetDiffOp.ext (Finsupp.ext fun k ↦ ?_)
    simp [add_assoc]
  zero := 0
  zero_add a := by
    refine JetDiffOp.ext (Finsupp.ext fun k ↦ ?_)
    simp
  add_zero a := by
    refine JetDiffOp.ext (Finsupp.ext fun k ↦ ?_)
    simp
  nsmul := nsmulRec
  add_comm a b := by
    refine JetDiffOp.ext (Finsupp.ext fun k ↦ ?_)
    simp [add_comm]
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := by
    refine JetDiffOp.ext (Finsupp.ext fun k ↦ ?_)
    simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by
    refine JetDiffOp.ext (Finsupp.ext fun k ↦ ?_)
    simp

/-- Action of a formal differential operator on a differential polynomial $G$:
$(\sum_k a_k D_x^k)(G) = \sum_k a_k D_x^k(G)$. -/
noncomputable def applyPoly (P : JetDiffOp R) (G : MvPolynomial ℕ R) : MvPolynomial ℕ R :=
  P.coeff.sum fun k a ↦ a * (⇑(natShiftDerivation R))^[k] G

/-- Definitional characterization of `JetDiffOp.applyPoly`. -/
lemma applyPoly_def (P : JetDiffOp R) (G : MvPolynomial ℕ R) :
    P.applyPoly G = P.coeff.sum fun k a ↦ a * (⇑(natShiftDerivation R))^[k] G := by
  rfl

/-- Action of the zero operator on a differential polynomial. -/
@[simp]
lemma applyPoly_zero (G : MvPolynomial ℕ R) :
    (0 : JetDiffOp R).applyPoly G = 0 := by
  rw [applyPoly_def, show (0 : JetDiffOp R).coeff = 0 from Finsupp.ext coeff_zero,
    Finsupp.sum_zero_index]

/-- Additivity of `JetDiffOp.applyPoly` in the differential operator. -/
@[simp]
lemma applyPoly_add (P Q : JetDiffOp R) (G : MvPolynomial ℕ R) :
    (P + Q).applyPoly G = P.applyPoly G + Q.applyPoly G := by
  rw [applyPoly_def, applyPoly_def, applyPoly_def,
    show (P + Q).coeff = P.coeff + Q.coeff from Finsupp.ext (coeff_add P Q)]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Action of `-P` on a differential polynomial. -/
@[simp]
lemma applyPoly_neg (P : JetDiffOp R) (G : MvPolynomial ℕ R) :
    (-P).applyPoly G = -P.applyPoly G := by
  have h := applyPoly_add P (-P) G
  rw [add_neg_cancel, applyPoly_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Action of `P - Q` on a differential polynomial. -/
@[simp]
lemma applyPoly_sub (P Q : JetDiffOp R) (G : MvPolynomial ℕ R) :
    (P - Q).applyPoly G = P.applyPoly G - Q.applyPoly G := by
  rw [sub_eq_add_neg, applyPoly_add, applyPoly_neg, ← sub_eq_add_neg]

/-- Action of a single-term operator `term k a` on a differential polynomial. -/
@[simp]
lemma applyPoly_term (k : ℕ) (a G : MvPolynomial ℕ R) :
    (term k a).applyPoly G = a * (⇑(natShiftDerivation R))^[k] G := by
  rw [applyPoly_def,
    show (term k a).coeff = Finsupp.single k a from Finsupp.ext (coeff_term k a),
    Finsupp.sum_single_index (zero_mul _)]

/-- Action of a multiplication operator `ofPoly a` on a differential polynomial. -/
@[simp]
lemma applyPoly_ofPoly (a G : MvPolynomial ℕ R) :
    (ofPoly a).applyPoly G = a * G := by
  rw [applyPoly_def,
    show (ofPoly a).coeff = Finsupp.single 0 a from Finsupp.ext (coeff_ofPoly a),
    Finsupp.sum_single_index (zero_mul _), Function.iterate_zero, id_eq]

/-- Action of a pure derivative operator `dxPow k` on a differential polynomial. -/
@[simp]
lemma applyPoly_dxPow (k : ℕ) (G : MvPolynomial ℕ R) :
    (dxPow (R := R) k).applyPoly G = (⇑(natShiftDerivation R))^[k] G := by
  rw [show dxPow (R := R) k = term k 1 from rfl, applyPoly_term, one_mul]

private lemma iterate_natShiftDerivation_add (k : ℕ) (G₁ G₂ : MvPolynomial ℕ R) :
    (⇑(natShiftDerivation R))^[k] (G₁ + G₂) =
      (⇑(natShiftDerivation R))^[k] G₁ + (⇑(natShiftDerivation R))^[k] G₂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private lemma iterate_natShiftDerivation_smul (k : ℕ) (r : R) (G : MvPolynomial ℕ R) :
    (⇑(natShiftDerivation R))^[k] (r • G) = r • (⇑(natShiftDerivation R))^[k] G := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact (natShiftDerivation R).toLinearMap.map_smul r _

/-- `R`-linear map induced by `JetDiffOp.applyPoly` on `MvPolynomial ℕ R`. -/
noncomputable def toLinearMap (P : JetDiffOp R) : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R where
  toFun := P.applyPoly
  map_add' G₁ G₂ := by
    simp only [applyPoly_def, Finsupp.sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iterate_natShiftDerivation_add, mul_add]
  map_smul' r G := by
    simp only [applyPoly_def, RingHom.id_apply, iterate_natShiftDerivation_smul, mul_smul_comm,
      Finsupp.sum]
    rw [← Finset.smul_sum]

@[simp]
lemma toLinearMap_apply (P : JetDiffOp R) (G : MvPolynomial ℕ R) :
    P.toLinearMap G = P.applyPoly G := by
  rfl

/-- The zero differential operator acts as the zero linear map. -/
@[simp]
lemma toLinearMap_zero :
    (0 : JetDiffOp R).toLinearMap = 0 := by
  refine LinearMap.ext fun G ↦ ?_
  simp

/-- Additivity of `JetDiffOp.toLinearMap`. -/
@[simp]
lemma toLinearMap_add (P Q : JetDiffOp R) :
    (P + Q).toLinearMap = P.toLinearMap + Q.toLinearMap := by
  refine LinearMap.ext fun G ↦ ?_
  simp

/-- Negation compatibility of `JetDiffOp.toLinearMap`. -/
@[simp]
lemma toLinearMap_neg (P : JetDiffOp R) :
    (-P).toLinearMap = -P.toLinearMap := by
  refine LinearMap.ext fun G ↦ ?_
  simp

/-- Subtraction compatibility of `JetDiffOp.toLinearMap`. -/
@[simp]
lemma toLinearMap_sub (P Q : JetDiffOp R) :
    (P - Q).toLinearMap = P.toLinearMap - Q.toLinearMap := by
  refine LinearMap.ext fun G ↦ ?_
  simp

private lemma iterate_natShiftDerivation_mem_differentialOperators (k : ℕ) :
    (((natShiftDerivation R : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R)) ^ k) ∈
      differentialOperators R (MvPolynomial ℕ R) (MvPolynomial ℕ R) (MvPolynomial ℕ R) k := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact (LinearMap.id : MvPolynomial ℕ R →ₗ[MvPolynomial ℕ R]
      MvPolynomial ℕ R).restrictScalars_mem_differentialOperators_zero (R := R)
  | succ k ih =>
    rw [pow_succ', add_comm k 1]
    exact comp_mem_differentialOperators (natShiftDerivation R).mem_differentialOperators_one ih

private lemma iterate_natShiftDerivation_coe_apply (k : ℕ) (G : MvPolynomial ℕ R) :
    (((natShiftDerivation R : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R)) ^ k) G =
      (⇑(natShiftDerivation R))^[k] G := by
  induction k generalizing G with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']
    rfl

/-- If every nonzero term of `P` has order `≤ m`, then `P.toLinearMap` belongs to the
Grothendieck differential operator submodule `TauCeti.differentialOperators` of order `m`. -/
theorem toLinearMap_mem_differentialOperators (P : JetDiffOp R) (m : ℕ)
    (hm : ∀ k ∈ P.coeff.support, k ≤ m) :
    P.toLinearMap ∈
      differentialOperators R (MvPolynomial ℕ R) (MvPolynomial ℕ R) (MvPolynomial ℕ R) m := by
  have hmap : P.toLinearMap = P.coeff.sum fun k a ↦
      a • (((natShiftDerivation R : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R)) ^ k) := by
    refine LinearMap.ext fun G ↦ ?_
    rw [toLinearMap_apply, applyPoly_def, Finsupp.sum, Finsupp.sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.smul_apply, smul_eq_mul, iterate_natShiftDerivation_coe_apply]
  rw [hmap, Finsupp.sum]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  have hmem_k := smul_mem_differentialOperators (P.coeff k)
    (iterate_natShiftDerivation_mem_differentialOperators (R := R) k)
  exact differentialOperators_mono (hm k hk) hmem_k

/-- Multiplication by a differential polynomial `a` defines a Grothendieck differential operator
of order `0`. -/
theorem toLinearMap_ofPoly_mem_differentialOperators (a : MvPolynomial ℕ R) :
    (ofPoly a).toLinearMap ∈
      differentialOperators R (MvPolynomial ℕ R) (MvPolynomial ℕ R)
        (MvPolynomial ℕ R) 0 := by
  refine toLinearMap_mem_differentialOperators (ofPoly a) 0 fun k hk ↦ ?_
  rw [show (ofPoly a).coeff = Finsupp.single 0 a from Finsupp.ext (coeff_ofPoly a)] at hk
  exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hk)).le

/-- The pure derivative operator $D_x^m$ defines a Grothendieck differential operator of order
`m`. -/
theorem toLinearMap_dxPow_mem_differentialOperators (m : ℕ) :
    (dxPow (R := R) m).toLinearMap ∈
      differentialOperators R (MvPolynomial ℕ R) (MvPolynomial ℕ R)
        (MvPolynomial ℕ R) m := by
  refine toLinearMap_mem_differentialOperators (dxPow (R := R) m) m fun k hk ↦ ?_
  rw [show (dxPow (R := R) m).coeff = Finsupp.single m (1 : MvPolynomial ℕ R) from
    Finsupp.ext (coeff_dxPow m)] at hk
  exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hk)).le

/-- Concrete non-vacuity witness: $D_x(X_0) = X_1$ in $R[X_n : n \in \mathbb{N}]$. -/
theorem applyPoly_dxPow_one_X_zero :
    (dxPow (R := R) 1).applyPoly (X 0) = X 1 := by
  rw [applyPoly_dxPow, Function.iterate_one, natShiftDerivation_X]

/-- Over any nontrivial commutative ring `R`, $D_x(X_0) = X_1$ is nonzero. -/
theorem applyPoly_dxPow_one_X_zero_ne_zero [Nontrivial R] :
    (dxPow (R := R) 1).applyPoly (X 0) ≠ 0 := by
  rw [applyPoly_dxPow_one_X_zero]
  exact X_ne_zero 1

/-- Strict-order witness: over any nontrivial commutative ring `R`, the first-order shift
operator $D_x$ does not belong to the order-`0` Grothendieck differential operator submodule. -/
theorem toLinearMap_dxPow_one_not_mem_differentialOperators_zero [Nontrivial R] :
    (dxPow (R := R) 1).toLinearMap ∉
      differentialOperators R (MvPolynomial ℕ R) (MvPolynomial ℕ R)
        (MvPolynomial ℕ R) 0 := by
  intro h0
  have h := DifferentialOperator.apply_eq_smul_one_of_mem_zero h0 (X 0)
  have h1 : (natShiftDerivation R) (1 : MvPolynomial ℕ R) = 0 := by
    rw [show (1 : MvPolynomial ℕ R) = algebraMap R (MvPolynomial ℕ R) 1 from
      (map_one (algebraMap R (MvPolynomial ℕ R))).symm, Derivation.map_algebraMap]
  rw [toLinearMap_apply, applyPoly_dxPow_one_X_zero, toLinearMap_apply, applyPoly_dxPow,
    Function.iterate_one, h1, smul_zero] at h
  exact X_ne_zero (R := R) 1 h

end JetDiffOp

/-- A formal integro-differential operator of order $1$ in $D_x^{-1}$:
$\mathcal{R} = \mathcal{R}_0 + \sum_j L_j D_x^{-1} (R_j \, \mathrm{I})$,
where the local differential operator $\mathcal{R}_0$ lives in `JetDiffOp R` and the nonlocal part
$\mathcal{R}_1$ is canonically represented in `MvPolynomial ℕ R ⊗[R] MvPolynomial ℕ R`. -/
@[ext]
structure JetIntDiffOp (R : Type*) [CommRing R] where
  /-- Local differential operator part $\mathcal{R}_0$. -/
  loc : JetDiffOp R
  /-- Nonlocal integral operator part $\mathcal{R}_1 \in A \otimes_R A$. -/
  nl : MvPolynomial ℕ R ⊗[R] MvPolynomial ℕ R

namespace JetIntDiffOp

variable {R : Type*} [CommRing R]

/-- Zero integro-differential operator. -/
noncomputable def zero : JetIntDiffOp R := ⟨0, 0⟩

/-- Addition of integro-differential operators. -/
noncomputable def add (A B : JetIntDiffOp R) : JetIntDiffOp R := ⟨A.loc + B.loc, A.nl + B.nl⟩

/-- Negation of an integro-differential operator. -/
noncomputable def neg (A : JetIntDiffOp R) : JetIntDiffOp R := ⟨-A.loc, -A.nl⟩

/-- Subtraction of integro-differential operators. -/
noncomputable def sub (A B : JetIntDiffOp R) : JetIntDiffOp R := ⟨A.loc - B.loc, A.nl - B.nl⟩

/-- Zero instance on `JetIntDiffOp R`. -/
noncomputable instance instZero : Zero (JetIntDiffOp R) := ⟨zero⟩

/-- Addition instance on `JetIntDiffOp R`. -/
noncomputable instance instAdd : Add (JetIntDiffOp R) := ⟨add⟩

/-- Negation instance on `JetIntDiffOp R`. -/
noncomputable instance instNeg : Neg (JetIntDiffOp R) := ⟨neg⟩

/-- Subtraction instance on `JetIntDiffOp R`. -/
noncomputable instance instSub : Sub (JetIntDiffOp R) := ⟨sub⟩

@[simp] lemma loc_zero : (0 : JetIntDiffOp R).loc = 0 := by rfl

@[simp] lemma nl_zero : (0 : JetIntDiffOp R).nl = 0 := by rfl

@[simp] lemma loc_add (A B : JetIntDiffOp R) : (A + B).loc = A.loc + B.loc := by rfl

@[simp] lemma nl_add (A B : JetIntDiffOp R) : (A + B).nl = A.nl + B.nl := by rfl

@[simp] lemma loc_neg (A : JetIntDiffOp R) : (-A).loc = -A.loc := by rfl

@[simp] lemma nl_neg (A : JetIntDiffOp R) : (-A).nl = -A.nl := by rfl

@[simp] lemma loc_sub (A B : JetIntDiffOp R) : (A - B).loc = A.loc - B.loc := by rfl

@[simp] lemma nl_sub (A B : JetIntDiffOp R) : (A - B).nl = A.nl - B.nl := by rfl

/-- Additive commutative group instance on `JetIntDiffOp R`. -/
noncomputable instance instAddCommGroup : AddCommGroup (JetIntDiffOp R) where
  add := (· + ·)
  add_assoc a b c := by
    refine JetIntDiffOp.ext ?_ ?_ <;> simp [add_assoc]
  zero := 0
  zero_add a := by
    refine JetIntDiffOp.ext ?_ ?_ <;> simp
  add_zero a := by
    refine JetIntDiffOp.ext ?_ ?_ <;> simp
  nsmul := nsmulRec
  add_comm a b := by
    refine JetIntDiffOp.ext ?_ ?_ <;> simp [add_comm]
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := by
    refine JetIntDiffOp.ext ?_ ?_ <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by
    refine JetIntDiffOp.ext ?_ ?_ <;> simp

end JetIntDiffOp

end MvPolynomial
